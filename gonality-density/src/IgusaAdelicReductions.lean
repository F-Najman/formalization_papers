import IgusaPoonenRepresentation
import Mathlib.Data.Nat.ChineseRemainder
import TauCeti.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-! # Finite congruence reductions of Poonen's adelic group -/

open Matrix IgusaGonality Filter Topology
open scoped MatrixGroups PadicInt BigOperators

namespace IgusaAdelic
noncomputable section

/-- Rational primes indexing the tame factors of the adelic group. -/
abbrev PrimeAway (p : ℕ) := {q : ℕ // q.Prime ∧ q ≠ p}

instance {p : ℕ} (q : PrimeAway p) : Fact q.val.Prime := ⟨q.property.1⟩

/-- The actual group of tame adelic actions with determinant one. -/
abbrev Tame (p : ℕ) := (q : PrimeAway p) → SL(2, ℤ_[q.val])

/-- Poonen's group for a fixed characteristic p. -/
abbrev S (p : ℕ) [Fact p.Prime] := ℤ_[p]ˣ × Tame p

/-- A prime dividing a tame level is prime to the characteristic. -/
abbrev factorPrime {p N : ℕ} (ht : ¬ p ∣ N) (q : N.primeFactors) : PrimeAway p :=
  ⟨q, Nat.prime_of_mem_primeFactors q.property,
    fun h => ht (h ▸ Nat.dvd_of_mem_primeFactors q.property)⟩

private instance factorPrimeFact {N : ℕ} (q : N.primeFactors) : Fact q.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors q.property⟩

/-- The residue ring of the prime-power factor of the tame level. -/
abbrev PrimePower (N : ℕ) (q : N.primeFactors) :=
  ZMod ((q : ℕ)^N.factorization q)

private instance primePowerNeZero {N : ℕ} (q : N.primeFactors) :
    NeZero ((q : ℕ)^N.factorization q) :=
  ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.property).ne_zero⟩

theorem factorPower_dvd {N : ℕ} (hn : N ≠ 0) (q : N.primeFactors) :
    (q : ℕ)^N.factorization q ∣ N :=
  ((Nat.prime_of_mem_primeFactors q.property).pow_dvd_iff_le_factorization hn).mpr le_rfl

private def crtMap {N : ℕ} (hn : N ≠ 0) : ZMod N →+* ((q : N.primeFactors) → PrimePower N q) where
  toFun x q := ZMod.castHom (factorPower_dvd hn q) (PrimePower N q) x
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

private theorem crtMap_surjective {N : ℕ} (hn : N ≠ 0) : Function.Surjective (crtMap hn) := by
  classical
  intro y
  let a (q : ℕ) := if h : q ∈ N.primeFactors then (y ⟨q,h⟩).val else 0
  let m (q : ℕ) := q ^ N.factorization q
  let x := Nat.chineseRemainderOfFinset a m N.primeFactors
    (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)
    (fun q hq r hr hne => Nat.coprime_pow_primes _ _
      (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hr) hne)
  refine ⟨(x.val : ZMod N), funext fun q => ?_⟩
  change ZMod.castHom (factorPower_dvd hn q) (PrimePower N q) (x.val : ZMod N) = y q
  rw [map_natCast, ← ZMod.natCast_zmod_val (y q), ZMod.natCast_eq_natCast_iff]
  simpa only [a, dite_eq_left q.property] using x.property q q.property

private theorem crtMap_injective {N : ℕ} (hn : N ≠ 0) : Function.Injective (crtMap hn) := by
  let : NeZero N := ⟨hn⟩
  have hc : Fintype.card (ZMod N) = Fintype.card ((q : N.primeFactors) → PrimePower N q) := by
    rw [ZMod.card, Fintype.card_pi]
    simp only [PrimePower, ZMod.card]
    exact Nat.prod_primeFactors_coe_pow_factorization hn
  exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hc)).mpr (crtMap_surjective hn)

private def crt {N : ℕ} (hn : N ≠ 0) : ZMod N ≃+* ((q : N.primeFactors) → PrimePower N q) :=
  RingEquiv.ofBijective (crtMap hn) ⟨crtMap_injective hn, crtMap_surjective hn⟩

section MatrixProduct

variable {ι : Type} (R : ι → Type) [∀ a, CommRing (R a)]

private def assembleSL (A : (a : ι) → SL(2, R a)) : SL(2, ((a : ι) → R a)) := by
  let M : Matrix (Fin 2) (Fin 2) ((a : ι) → R a) := fun i j a => (A a).val i j
  refine ⟨M, funext fun a => ?_⟩
  let ev := Pi.evalRingHom R a
  change ev M.det = 1
  exact (ev.map_det M).trans (A a).property

private theorem assembleSL_eval (A : (a : ι) → SL(2, R a)) (a : ι) :
    SpecialLinearGroup.map (Pi.evalRingHom R a) (assembleSL R A) = A a := rfl

private theorem slPi_ext {A B : SL(2, ((a : ι) → R a))}
    (h : ∀ a, SpecialLinearGroup.map (Pi.evalRingHom R a) A =
      SpecialLinearGroup.map (Pi.evalRingHom R a) B) : A = B := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact funext fun a => congrArg (fun M : SL(2, R a) => M.val i j) (h a)

private def slPi : ((a : ι) → SL(2, R a)) →* SL(2, ((a : ι) → R a)) where
  toFun := assembleSL R
  map_one' := slPi_ext R fun a => (assembleSL_eval R 1 a).trans (map_one _).symm
  map_mul' A B := slPi_ext R fun a => by
    rw [assembleSL_eval, map_mul, assembleSL_eval, assembleSL_eval]
    rfl

end MatrixProduct

private def localReductions {p N : ℕ} (ht : ¬ p ∣ N) :
    Tame p →* ((q : N.primeFactors) → SL(2, PrimePower N q)) where
  toFun A q := SpecialLinearGroup.map (PadicInt.toZModPow (p := q.val) (N.factorization q))
      (A (factorPrime ht q))
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

/-- Simultaneous tame reduction modulo N, defined by the prime-power CRT. -/
def tameReduction {p N : ℕ} (hn : N ≠ 0) (ht : ¬ p ∣ N) : Tame p →* SL(2, ZMod N) :=
  (SpecialLinearGroup.map (crt hn).symm.toRingHom).comp
    ((slPi (PrimePower N)).comp (localReductions ht))

/-- At each prime dividing N the simultaneous reduction is the local truncation. -/
theorem tameReduction_apply_prime {p N : ℕ} (hn : N ≠ 0) (ht : ¬ p ∣ N) (A : Tame p)
    (q : N.primeFactors) :
    SpecialLinearGroup.map (ZMod.castHom (factorPower_dvd hn q) (PrimePower N q))
      (tameReduction hn ht A) =
      SpecialLinearGroup.map (PadicInt.toZModPow (p := q.val) (N.factorization q))
        (A (factorPrime ht q)) := by
  let ev := Pi.evalRingHom (PrimePower N) q
  have hc : (ZMod.castHom (factorPower_dvd hn q) (PrimePower N q)).comp (crt hn).symm.toRingHom = ev := by
    apply RingHom.ext
    intro x
    exact congrFun ((crt hn).apply_symm_apply x) q
  change SpecialLinearGroup.map _ (SpecialLinearGroup.map _ (assembleSL _ (localReductions ht A))) = _
  rw [← MonoidHom.comp_apply, SpecialLinearGroup.map_comp_map, hc, assembleSL_eval]
  rfl

/-- Equality of tame matrices is detected at all prime-power factors. -/
theorem sl_crt_ext {N : ℕ} (hn : N ≠ 0) {A B : SL(2, ZMod N)}
    (h : ∀ q : N.primeFactors,
      SpecialLinearGroup.map (ZMod.castHom (factorPower_dvd hn q) (PrimePower N q)) A =
      SpecialLinearGroup.map (ZMod.castHom (factorPower_dvd hn q) (PrimePower N q)) B) : A = B := by
  apply Subtype.ext
  ext i j
  apply crtMap_injective hn
  exact funext fun q => congrArg (fun M : SL(2, PrimePower N q) => M.val i j) (h q)

private def integralDiagonal (p : ℕ) (A : SL(2, ℤ)) : Tame p :=
  fun q => SpecialLinearGroup.map (Int.castRingHom ℤ_[q.val]) A

/-- Tame reduction of an integral diagonal element is its usual reduction. -/
theorem tameReduction_integral {p N : ℕ} (hn : N ≠ 0) (ht : ¬ p ∣ N) (A : SL(2, ℤ)) :
    tameReduction hn ht (integralDiagonal p A) =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A := by
  apply sl_crt_ext hn
  intro q
  rw [tameReduction_apply_prime]
  apply Subtype.ext
  ext i j
  change PadicInt.toZModPow (N.factorization q) (A.val i j : ℤ_[q.val]) =
    ZMod.castHom (factorPower_dvd hn q) (PrimePower N q) (A.val i j : ZMod N)
  rw [map_intCast, map_intCast]

/-- Tame reduction is onto, using surjectivity of integral SL₂ reduction. -/
theorem tameReduction_surjective {p N : ℕ} (hn : N ≠ 0) (ht : ¬ p ∣ N) :
    Function.Surjective (tameReduction hn ht) := by
  intro A
  obtain ⟨B,hB⟩ := SpecialLinearGroup.map_intCast_zmod_surjective (n := Fin 2) (d := N) A
  exact ⟨integralDiagonal p B, (tameReduction_integral hn ht B).trans hB⟩

/-- A positive tame level together with any nonnegative wild exponent. -/
structure Level (p : ℕ) where
  e : ℕ
  N : ℕ
  pos : 0 < N
  tame : ¬ p ∣ N

instance {p : ℕ} [Fact p.Prime] : Nonempty (Level p) :=
  ⟨⟨0, 1, by decide, Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt⟩⟩

variable {p : ℕ} [Fact p.Prime]

/-- The finite reduction of Poonen's full adelic group at the specified level. -/
def reduction (L : Level p) : S p →* LevelGroup p L.e L.N :=
  (PadicInt.unitsToZModPow L.e).toMonoidHom.prodMap (tameReduction L.pos.ne' L.tame)

/-- All finite level quotients of the adelic group are attained. -/
theorem reduction_surjective (L : Level p) : Function.Surjective (reduction L) := by
  rintro ⟨u,A⟩
  obtain ⟨v,hv⟩ := PadicInt.unitsToZModPow_surjective L.e u
  obtain ⟨B,hB⟩ := tameReduction_surjective L.pos.ne' L.tame A
  exact ⟨(v,B), Prod.ext hv hB⟩

omit [Fact p.Prime] in
private theorem tameReduction_compatible {N M : ℕ} (hN : N ≠ 0) (hM : M ≠ 0)
    (htN : ¬ p ∣ N) (htM : ¬ p ∣ M) (hNM : N ∣ M) (A : Tame p) :
    SpecialLinearGroup.map (ZMod.castHom hNM (ZMod N)) (tameReduction hM htM A) =
      tameReduction hN htN A := by
  apply sl_crt_ext hN
  intro q
  let r : M.primeFactors := ⟨q, Nat.primeFactors_mono hNM hM q.property⟩
  have hpow : N.factorization q ≤ M.factorization r :=
    (Nat.factorization_le_iff_dvd hN hM).mpr hNM q
  have hqr : (q : ℕ)^N.factorization q ∣ (r : ℕ)^M.factorization r := pow_dvd_pow _ hpow
  let c := ZMod.castHom hqr (PrimePower N q)
  have hc : (ZMod.castHom (factorPower_dvd hN q) (PrimePower N q)).comp
      (ZMod.castHom hNM (ZMod N)) =
      c.comp (ZMod.castHom (factorPower_dvd hM r) (PrimePower M r)) :=
    Subsingleton.elim _ _
  rw [← MonoidHom.comp_apply, SpecialLinearGroup.map_comp_map, hc,
    ← SpecialLinearGroup.map_comp_map, MonoidHom.comp_apply,
    tameReduction_apply_prime, tameReduction_apply_prime,
    ← MonoidHom.comp_apply, SpecialLinearGroup.map_comp_map]
  have H := PadicInt.zmod_cast_comp_toZModPow (p := q.val) _ _ hpow
  change c.comp (PadicInt.toZModPow (p := q.val) (M.factorization r)) = _ at H
  rw [H]

/-- Simultaneous reduction factors through any larger wild and divisible tame level. -/
theorem reduction_compatible {L M : Level p} (he : L.e ≤ M.e) (hN : L.N ∣ M.N)
    (x : S p) :
    ((ZMod.unitsMap (pow_dvd_pow p he)).prodMap
      (SpecialLinearGroup.map (ZMod.castHom hN (ZMod L.N)))) (reduction M x) = reduction L x :=
  Prod.ext (PadicInt.unitsMap_unitsToZModPow (pow_dvd_pow p he) x.1)
    (tameReduction_compatible L.pos.ne' M.pos.ne' L.tame M.tame hN x.2)

private def commonLevel (L M : Level p) : Level p :=
  ⟨max L.e M.e, L.N * M.N, Nat.mul_pos L.pos M.pos,
    fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim L.tame M.tame⟩

/-- The finite reduction kernels are downward directed. -/
theorem reduction_kernels_directed : Directed (· ≥ ·) (fun L : Level p => (reduction L).ker) := by
  intro L M
  refine ⟨commonLevel L M, ?_, ?_⟩
  · intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← reduction_compatible (L := L) (M := commonLevel L M) (le_max_left _ _)
      (dvd_mul_right _ _), hx, map_one]
  · intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [← reduction_compatible (L := M) (M := commonLevel L M) (le_max_right _ _)
      (dvd_mul_left _ _), hx, map_one]

/-- The inverse images of a homomorphism's finite reduction images are directed. -/
theorem reduction_image_comaps_directed {A : Type} [Group A] (ρ : A →* S p) :
    Directed (· ≥ ·) (fun L : Level p => ((reduction L).comp ρ).range.comap (reduction L)) := by
  have mono {L M : Level p} (he : L.e ≤ M.e) (hN : L.N ∣ M.N) :
      ((reduction M).comp ρ).range.comap (reduction M) ≤
        ((reduction L).comp ρ).range.comap (reduction L) := by
    rintro x ⟨a,ha⟩
    change reduction M (ρ a) = reduction M x at ha
    refine ⟨a,?_⟩
    change reduction L (ρ a) = reduction L x
    rw [← reduction_compatible he hN (ρ a), ← reduction_compatible he hN x, ha]
  intro L M
  exact ⟨commonLevel L M, mono (le_max_left _ _) (dvd_mul_right _ _),
    mono (le_max_right _ _) (dvd_mul_left _ _)⟩

private def primePowerLevel (q : PrimeAway p) (n : ℕ) : Level p :=
  ⟨0, q.val^n, pow_pos q.property.1.pos _, fun h =>
    q.property.2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) q.property.1).mp
      ((Fact.out : p.Prime).dvd_of_dvd_pow h)).symm⟩

/-- Two adelic elements with identical residues at every level are equal. -/
theorem reduction_separates {x y : S p} (h : ∀ L, reduction L x = reduction L y) : x = y := by
  apply Prod.ext
  · apply Units.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    let L : Level p := ⟨n, 1, by decide, Nat.not_dvd_of_pos_of_lt
      (by decide) (Fact.out : p.Prime).one_lt⟩
    exact congrArg Units.val (congrArg Prod.fst (h L))
  · funext q
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (q.val^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    | succ n =>
      let L := primePowerLevel q (n+1)
      let r : L.N.primeFactors := ⟨q.val, Nat.mem_primeFactors.mpr
        ⟨q.property.1, dvd_pow_self _ (Nat.succ_ne_zero n), L.pos.ne'⟩⟩
      have hh := congrArg Prod.snd (h L)
      change tameReduction L.pos.ne' L.tame x.2 = tameReduction L.pos.ne' L.tame y.2 at hh
      have HH := congrArg (SpecialLinearGroup.map
        (ZMod.castHom (factorPower_dvd L.pos.ne' r) (PrimePower L.N r))) hh
      rw [tameReduction_apply_prime, tameReduction_apply_prime] at HH
      have he := congrArg (fun B : SL(2, PrimePower L.N r) => B.val i j) HH
      change PadicInt.toZModPow (p := q.val) (L.N.factorization q.val)
          ((x.2 q).val i j) =
        PadicInt.toZModPow (p := q.val) (L.N.factorization q.val) ((y.2 q).val i j) at he
      have hfac : L.N.factorization q.val = n+1 := Nat.factorization_pow_self q.property.1
      have transport {k : ℕ} (hk : k = n+1)
          (H : PadicInt.toZModPow (p := q.val) k ((x.2 q).val i j) =
            PadicInt.toZModPow (p := q.val) k ((y.2 q).val i j)) :
          PadicInt.toZModPow (p := q.val) (n+1) ((x.2 q).val i j) =
            PadicInt.toZModPow (p := q.val) (n+1) ((y.2 q).val i j) := by
        subst k
        exact H
      exact transport hfac he

/-- Congruence kernels are closed in the product topology. -/
theorem reduction_ker_isClosed (L : Level p) : IsClosed ((reduction L).ker : Set (S p)) := by
  let wild : Set (S p) := {x | PadicInt.unitsToZModPow L.e x.1 = 1}
  let localSet (q : L.N.primeFactors) : Set (S p) :=
    {x | SpecialLinearGroup.map (PadicInt.toZModPow (p := q.val) (L.N.factorization q))
      (x.2 (factorPrime L.tame q)) = 1}
  have hw : IsClosed wild :=
    isClosed_eq ((PadicInt.unitsToZModPow (p := p) L.e).continuous.comp continuous_fst) continuous_const
  have ht (q : L.N.primeFactors) : IsClosed (localSet q) := by
    have hc : Continuous (SpecialLinearGroup.map (n := Fin 2)
        (PadicInt.toZModPow (p := q.val) (L.N.factorization q))) :=
      (PadicInt.continuous_toZModPow (p := q.val) (L.N.factorization q)).specialLinearGroup_map
    exact isClosed_eq (hc.comp ((continuous_apply (factorPrime L.tame q)).comp continuous_snd))
      continuous_const
  have he : ((reduction L).ker : Set (S p)) = wild ∩ ⋂ q, localSet q := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe, MonoidHom.mem_ker, wild, localSet,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨congrArg Prod.fst h, fun q => ?_⟩
      have hh := congrArg Prod.snd h
      change tameReduction L.pos.ne' L.tame x.2 = 1 at hh
      have H := congrArg (SpecialLinearGroup.map
        (ZMod.castHom (factorPower_dvd L.pos.ne' q) (PrimePower L.N q))) hh
      rwa [tameReduction_apply_prime, map_one] at H
    · rintro ⟨h,h'⟩
      refine Prod.ext h ?_
      change tameReduction L.pos.ne' L.tame x.2 = 1
      apply sl_crt_ext L.pos.ne'
      intro q
      rw [tameReduction_apply_prime, map_one]
      exact h' q
  rw [he]
  exact hw.inter (isClosed_iInter ht)

/-- The finite congruence kernels are cofinal among neighborhoods of the identity. -/
theorem exists_reduction_ker_subset {U : Set (S p)} (hU : U ∈ 𝓝 (1 : S p)) :
    ∃ L : Level p, ((reduction L).ker : Set (S p)) ⊆ U := by
  classical
  obtain ⟨V, hVU, hV, h1⟩ := mem_nhds_iff.mp hU
  by_contra! h
  let C (L : Level p) := ((reduction L).ker : Set (S p)) ∩ Vᶜ
  have hC (L : Level p) : IsClosed (C L) := (reduction_ker_isClosed L).inter hV.isClosed_compl
  have hfin (I : Finset (Level p)) : ∃ L : Level p, ∀ i ∈ I, (reduction L).ker ≤ (reduction i).ker := by
    induction I using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary (Level p), by simp⟩
    | insert i J _ ih =>
      obtain ⟨L,hL⟩ := ih
      obtain ⟨M,hMi,hML⟩ := reduction_kernels_directed i L
      refine ⟨M, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hMi
      · exact hML.trans (hL j hj)
  have hNonempty (I : Finset (Level p)) : (⋂ L ∈ I, C L).Nonempty := by
    obtain ⟨L,hL⟩ := hfin I
    obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp (h L)
    refine ⟨x, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
    exact ⟨hL i hi hx, fun hxv => hxu (hVU hxv)⟩
  obtain ⟨x,hx⟩ := CompactSpace.iInter_nonempty hC hNonempty
  have he : x = 1 := reduction_separates fun L => by
    have hh := (Set.mem_iInter.mp hx L).1
    rw [SetLike.mem_coe, MonoidHom.mem_ker] at hh
    rw [map_one, hh]
  exact (Set.mem_iInter.mp hx (Classical.arbitrary (Level p))).2 (he ▸ h1)

/-- For a closed adelic image the finite reductions recover the full image. -/
theorem range_eq_iInf_reduction {A : Type} [Group A] (ρ : A →* S p)
    (hclosed : IsClosed (ρ.range : Set (S p))) :
    ρ.range = ⨅ L, ((reduction L).comp ρ).range.comap (reduction L) :=
  IgusaPoonen.range_eq_iInf_comap_range_of_isClosed ρ reduction hclosed
    (fun _ hU => exists_reduction_ker_subset hU)

open AlgebraicGeometry TauCeti in
/-- The finite modular-quotient comparisons give Poonen's index bound for
a continuous representation into the actual adelic group. -/
theorem adelic_image_index_bound {k F A : Type} [Field k] [IsAlgClosed k]
    [Field F] [Algebra k F] [CharP k p] [Group A] [TopologicalSpace A] [CompactSpace A]
    (ρ : A →* S p) (hρ : Continuous ρ) (hF : IsFunctionField k F)
    {d : ℕ} (hd : gonality k F ≤ d)
    (j : ∀ L : Level p, (IgusaAllTame.modularQuotient k p L.N L.pos L.tame L.e
      (IgusaPoonen.signEnlargement ((reduction L).comp ρ).range)).toScheme.functionField →ₐ[k] F) :
    ρ.range.FiniteIndex ∧ ρ.range.index ≤ (24 * (p^2+1) * d) / (p-1) := by
  have hc : IsClosed (ρ.range : Set (S p)) := (isCompact_range hρ).isClosed
  exact IgusaPoonen.representation_range_index_bound ρ Level.e Level.N reduction reduction_surjective
    Level.pos Level.tame (reduction_image_comaps_directed ρ) (range_eq_iInf_reduction ρ hc) hF hd j

#print axioms reduction_surjective
#print axioms reduction_kernels_directed
#print axioms reduction_image_comaps_directed
#print axioms reduction_separates
#print axioms exists_reduction_ker_subset
#print axioms range_eq_iInf_reduction
#print axioms adelic_image_index_bound

end
end IgusaAdelic
