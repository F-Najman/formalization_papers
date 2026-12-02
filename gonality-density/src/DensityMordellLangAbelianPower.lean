import DensityMordellLangSteinAbelian
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth

/-!
# Étaleness of multiplication by an invertible integer

Over a square-zero extension, the kernel of reduction for points of a smooth
commutative group has an additive group law. Multiplication by an invertible
integer on that kernel is bijective, so lifts with prescribed power are unique.
-/

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace GonalityDensity

universe u

noncomputable section

section Ring

variable {R A : Type u} [CommRing R] [CommRing A] (I : Ideal R)

private theorem mul_eq_zero_of_mem_squareZero (hI : I ^ 2 = ⊥) {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rw [← pow_two, hI, Ideal.mem_bot] at h
  exact h

private theorem sub_mem_of_quotient_eq {a b : R}
    (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a - b ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h, sub_self]

private def squareZeroTriples : Subring (R × R × R) where
  carrier := {z | Ideal.Quotient.mk I z.1 = Ideal.Quotient.mk I z.2.2 ∧
    Ideal.Quotient.mk I z.2.1 = Ideal.Quotient.mk I z.2.2}
  zero_mem' := ⟨rfl, rfl⟩
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := by
    change Ideal.Quotient.mk I x.1 = Ideal.Quotient.mk I x.2.2 ∧
      Ideal.Quotient.mk I x.2.1 = Ideal.Quotient.mk I x.2.2 at hx
    change Ideal.Quotient.mk I y.1 = Ideal.Quotient.mk I y.2.2 ∧
      Ideal.Quotient.mk I y.2.1 = Ideal.Quotient.mk I y.2.2 at hy
    exact ⟨by simp only [Prod.fst_add, Prod.snd_add, map_add, hx.1, hy.1],
      by simp only [Prod.fst_add, Prod.snd_add, map_add, hx.2, hy.2]⟩
  mul_mem' {x y} hx hy := by
    change Ideal.Quotient.mk I x.1 = Ideal.Quotient.mk I x.2.2 ∧
      Ideal.Quotient.mk I x.2.1 = Ideal.Quotient.mk I x.2.2 at hx
    change Ideal.Quotient.mk I y.1 = Ideal.Quotient.mk I y.2.2 ∧
      Ideal.Quotient.mk I y.2.1 = Ideal.Quotient.mk I y.2.2 at hy
    exact ⟨by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, hx.1, hy.1],
      by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, hx.2, hy.2]⟩
  neg_mem' {x} hx := by
    change Ideal.Quotient.mk I x.1 = Ideal.Quotient.mk I x.2.2 ∧
      Ideal.Quotient.mk I x.2.1 = Ideal.Quotient.mk I x.2.2 at hx
    exact ⟨by simp only [Prod.fst_neg, Prod.snd_neg, map_neg, hx.1],
      by simp only [Prod.fst_neg, Prod.snd_neg, map_neg, hx.2]⟩

private def squareZeroFirst : squareZeroTriples I →+* R :=
  (RingHom.fst R (R × R)).comp (squareZeroTriples I).subtype

private def squareZeroSecond : squareZeroTriples I →+* R :=
  ((RingHom.fst R R).comp (RingHom.snd R (R × R))).comp (squareZeroTriples I).subtype

private def squareZeroThird : squareZeroTriples I →+* R :=
  ((RingHom.snd R R).comp (RingHom.snd R (R × R))).comp (squareZeroTriples I).subtype

private def squareZeroDiagonal : R →+* squareZeroTriples I where
  toFun x := ⟨(x, x, x), ⟨rfl, rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def squareZeroTriple (a b c : A →+* R)
    (ha : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp c)
    (hb : (Ideal.Quotient.mk I).comp b = (Ideal.Quotient.mk I).comp c) : A →+* squareZeroTriples I where
  toFun v := ⟨(a v, b v, c v), ⟨DFunLike.congr_fun ha v, DFunLike.congr_fun hb v⟩⟩
  map_zero' := by apply Subtype.ext; exact Prod.ext (a.map_zero) (Prod.ext (b.map_zero) (c.map_zero))
  map_one' := by apply Subtype.ext; exact Prod.ext (a.map_one) (Prod.ext (b.map_one) (c.map_one))
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (a.map_add x y) (Prod.ext (b.map_add x y) (c.map_add x y))
  map_mul' x y := by
    apply Subtype.ext
    exact Prod.ext (a.map_mul x y) (Prod.ext (b.map_mul x y) (c.map_mul x y))

private theorem squareZeroFirst_hasSquareZeroKer (hI : I ^ 2 = ⊥) :
    RingHom.ker (squareZeroFirst I) * RingHom.ker (squareZeroFirst I) = ⊥ := by
  apply le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro a ha b hb
  apply Ideal.mem_bot.mpr
  have ha0 : a.val.1 = 0 := ha
  have hb0 : b.val.1 = 0 := hb
  have ha3 : a.val.2.2 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [ha0, map_zero] using a.property.1.symm
  have hb3 : b.val.2.2 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [hb0, map_zero] using b.property.1.symm
  have ha2 : a.val.2.1 ∈ I := by
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (a.property.2.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha3))
  have hb2 : b.val.2.1 ∈ I := by
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (b.property.2.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hb3))
  apply Subtype.ext
  exact Prod.ext (by change a.val.1 * b.val.1 = 0; simp [ha0])
    (Prod.ext (mul_eq_zero_of_mem_squareZero I hI ha2 hb2)
      (mul_eq_zero_of_mem_squareZero I hI ha3 hb3))

private def squareZeroMix (hI : I ^ 2 = ⊥) (t : R) {a c : A →+* R}
    (ha : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp c) :
    A →+* R where
  toFun v := c v + t * (a v - c v)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [map_add]; ring
  map_mul' x y := by
    have h := mul_eq_zero_of_mem_squareZero I hI
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun ha x))
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun ha y))
    simp only [map_mul]
    linear_combination (t - t^2) * h

private def squareZeroSum (hI : I ^ 2 = ⊥) {a b c : A →+* R}
    (ha : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp c)
    (hb : (Ideal.Quotient.mk I).comp b = (Ideal.Quotient.mk I).comp c) : A →+* R where
  toFun x := a x + b x - c x
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [map_add]; ring
  map_mul' x y := by
    have h₁ := mul_eq_zero_of_mem_squareZero I hI
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun ha x))
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun hb y))
    have h₂ := mul_eq_zero_of_mem_squareZero I hI
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun hb x))
      (sub_mem_of_quotient_eq I (DFunLike.congr_fun ha y))
    simp only [map_mul]
    linear_combination -h₁ - h₂

end Ring

section Scheme

variable {k : Type u} [CommRing k]
variable {R A : Type u} [CommRing R] [CommRing A]

local notation "Sp[" a "]" => Spec.map (CommRingCat.ofHom a)

private abbrev overRing (r : k →+* R) : Over (Spec (CommRingCat.of k)) := Over.mk (Sp[r])

private def overRingMap {R S : Type u} [CommRing R] [CommRing S]
    {r : k →+* R} {s : k →+* S} (a : R →+* S) (h : a.comp r = s) :
    overRing s ⟶ overRing r :=
  Over.homMk (Sp[a]) (by
    change Sp[a] ≫ Sp[r] = Sp[s]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

private theorem eq_of_comp_chart {G : Scheme.{u}} (i : Spec (CommRingCat.of A) ⟶ G)
    [IsOpenImmersion i] {a b : A →+* R} (h : Sp[a] ≫ i = Sp[b] ≫ i) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono i).mp h))

private theorem exists_coordinate_of_range {G : Scheme.{u}} (i : Spec (CommRingCat.of A) ⟶ G)
    [IsOpenImmersion i] (x : Spec (CommRingCat.of R) ⟶ G)
    (h : Set.range x ⊆ Set.range i) : ∃ a : A →+* R, Sp[a] ≫ i = x := by
  let y := IsOpenImmersion.lift i x h
  exact ⟨(Spec.preimage y).hom, by
    simpa only [CommRingCat.ofHom_hom, Spec.map_preimage] using IsOpenImmersion.lift_fac i x h⟩

variable (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
variable (i : Spec (CommRingCat.of A) ⟶ G.left) [IsOpenImmersion i]
variable (a₀ : A →+* k) (hi₀ : Sp[a₀] ≫ i = (η[G]).left)
variable (r : k →+* R) (I : Ideal R)

omit [IsOpenImmersion i] in
include hi₀ in
private theorem unit_coordinate :
    Sp[r.comp a₀] ≫ i = (1 : overRing r ⟶ G).left := by
  change Sp[r.comp a₀] ≫ i = Sp[r] ≫ (η[G]).left
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hi₀]

omit [GrpObj G] [IsOpenImmersion i] in
private theorem chart_coordinate_over_base (s : k →+* A) (hi : Sp[s] = i ≫ G.hom)
    (x : overRing r ⟶ G) (a : A →+* R) (hx : Sp[a] ≫ i = x.left) :
    a.comp s = r := by
  have h : Sp[a.comp s] = Sp[r] := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hi, ← Category.assoc, hx]
    exact Over.w x
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

include hi₀ in
private theorem exists_chart_coordinate (x : overRing r ⟶ G)
    (hx : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1) (hI : I ^ 2 = ⊥) :
    ∃ a : A →+* R, Sp[a] ≫ i = x.left := by
  let q := Sp[Ideal.Quotient.mk I]
  have hThick : IsFirstOrderThickening q := by
    change IsFirstOrderThickening (Sp[Ideal.Quotient.mk I])
    exact IsFirstOrderThickening.SpecMap_quotient_mk (B := CommRingCat.of R) hI
  refine exists_coordinate_of_range i x.left ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨t', rfl⟩ := q.surjective t
  have he : q ≫ x.left = Sp[(Ideal.Quotient.mk I).comp r] ≫ (η[G]).left :=
    congrArg Over.Hom.left hx
  have hp := congrArg (fun f : Spec (CommRingCat.of (R ⧸ I)) ⟶ G.left => f t') he
  change x.left (q t') = (η[G]).left (Sp[(Ideal.Quotient.mk I).comp r] t') at hp
  rw [hp, ← hi₀, Scheme.Hom.comp_apply]
  exact Set.mem_range_self _

include hi₀ in
private theorem chart_coordinates_reduce (x : overRing r ⟶ G) {a : A →+* R}
    (ha : Sp[a] ≫ i = x.left)
    (hx : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1) :
    (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp (r.comp a₀) := by
  apply eq_of_comp_chart i
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ha]
  have hh := congrArg Over.Hom.left hx
  exact hh.trans (unit_coordinate G i a₀ hi₀ ((Ideal.Quotient.mk I).comp r)).symm

private def chartPoint (s : k →+* A) (hi : Sp[s] = i ≫ G.hom) (a : A →+* R)
    (ha : a.comp s = r) : overRing r ⟶ G :=
  Over.homMk (Sp[a] ≫ i) (by
    change (Sp[a] ≫ i) ≫ G.hom = Sp[r]
    rw [Category.assoc, ← hi, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ha])

include hi₀ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem chart_multiplication (x y : overRing r ⟶ G)
    (hx : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1)
    (hy : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ y = 1)
    {a b : A →+* R} (ha : Sp[a] ≫ i = x.left) (hb : Sp[b] ≫ i = y.left)
    (hI : I ^ 2 = ⊥) :
    Sp[squareZeroSum I hI (chart_coordinates_reduce G i a₀ hi₀ r I x ha hx)
      (chart_coordinates_reduce G i a₀ hi₀ r I y hb hy)] ≫ i = (x * y).left := by
  let c := r.comp a₀
  let ra := chart_coordinates_reduce G i a₀ hi₀ r I x ha hx
  let rb := chart_coordinates_reduce G i a₀ hi₀ r I y hb hy
  let s := (Spec.preimage (i ≫ G.hom)).hom
  have hs : Sp[s] = i ≫ G.hom := Spec.map_preimage _
  have haS := chart_coordinate_over_base G i r s hs x a ha
  have hbS := chart_coordinate_over_base G i r s hs y b hb
  have hcS := chart_coordinate_over_base G i r s hs 1 c (unit_coordinate G i a₀ hi₀ r)
  let r' := (squareZeroDiagonal I).comp r
  let a' := squareZeroTriple I a c c ra rfl
  let b' := squareZeroTriple I c b c rfl rb
  have ha' : a'.comp s = r' := by
    apply RingHom.ext
    intro t
    apply Subtype.ext
    exact Prod.ext (DFunLike.congr_fun haS t)
      (Prod.ext (DFunLike.congr_fun hcS t) (DFunLike.congr_fun hcS t))
  have hb' : b'.comp s = r' := by
    apply RingHom.ext
    intro t
    apply Subtype.ext
    exact Prod.ext (DFunLike.congr_fun hcS t)
      (Prod.ext (DFunLike.congr_fun hbS t) (DFunLike.congr_fun hcS t))
  let x' := chartPoint G i r' s hs a' ha'
  let y' := chartPoint G i r' s hs b' hb'
  let p₁ := overRingMap (r := r') (s := r) (squareZeroFirst I) rfl
  let p₂ := overRingMap (r := r') (s := r) (squareZeroSecond I) rfl
  let p₃ := overRingMap (r := r') (s := r) (squareZeroThird I) rfl
  have hp₁x : p₁ ≫ x' = x := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroFirst I] ≫ Sp[a'] ≫ i = x.left
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact ha
  have hp₁y : p₁ ≫ y' = 1 := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroFirst I] ≫ Sp[b'] ≫ i = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact unit_coordinate G i a₀ hi₀ r
  have hp₂x : p₂ ≫ x' = 1 := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroSecond I] ≫ Sp[a'] ≫ i = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact unit_coordinate G i a₀ hi₀ r
  have hp₂y : p₂ ≫ y' = y := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroSecond I] ≫ Sp[b'] ≫ i = y.left
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hb
  have hp₃x : p₃ ≫ x' = 1 := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroThird I] ≫ Sp[a'] ≫ i = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact unit_coordinate G i a₀ hi₀ r
  have hp₃y : p₃ ≫ y' = 1 := by
    apply Over.OverMorphism.ext
    change Sp[squareZeroThird I] ≫ Sp[b'] ≫ i = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact unit_coordinate G i a₀ hi₀ r
  have h₁ : p₁ ≫ (x' * y') = x := by rw [MonObj.comp_mul, hp₁x, hp₁y, _root_.mul_one]
  have h₂ : p₂ ≫ (x' * y') = y := by rw [MonObj.comp_mul, hp₂x, hp₂y, _root_.one_mul]
  have h₃ : p₃ ≫ (x' * y') = 1 := by rw [MonObj.comp_mul, hp₃x, hp₃y, _root_.one_mul]
  have hThick : IsFirstOrderThickening p₁.left :=
    (IsFirstOrderThickening.SpecMap_iff (CommRingCat.ofHom (squareZeroFirst I))
      (fun t => ⟨squareZeroDiagonal I t, rfl⟩)).mpr (squareZeroFirst_hasSquareZeroKer I hI)
  have hRange : Set.range (x' * y').left ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := p₁.left.surjective t
    have he := congrArg (fun f : overRing r ⟶ G => f.left z) h₁
    change (x' * y').left (p₁.left z) = x.left z at he
    rw [he, ← ha, Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  obtain ⟨t, ht⟩ := exists_coordinate_of_range i (x' * y').left hRange
  have hta : (squareZeroFirst I).comp t = a := by
    apply eq_of_comp_chart i
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ht, ha]
    exact congrArg Over.Hom.left h₁
  have htb : (squareZeroSecond I).comp t = b := by
    apply eq_of_comp_chart i
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ht, hb]
    exact congrArg Over.Hom.left h₂
  have htc : (squareZeroThird I).comp t = c := by
    apply eq_of_comp_chart i
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ht, unit_coordinate G i a₀ hi₀ r]
    exact congrArg Over.Hom.left h₃
  let m := squareZeroSum I hI (a := squareZeroFirst I) (b := squareZeroSecond I)
    (c := squareZeroThird I) (by ext v; exact v.property.1) (by ext v; exact v.property.2)
  let d := overRingMap (r := r') (s := r) m (by ext z; change r z + r z - r z = r z; ring)
  have hd₁ : d ≫ x' = x := by
    apply Over.OverMorphism.ext
    change Sp[m] ≫ Sp[a'] ≫ i = x.left
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← ha]
    congr 2
    ext v
    change a v + c v - c v = a v
    ring
  have hd₂ : d ≫ y' = y := by
    apply Over.OverMorphism.ext
    change Sp[m] ≫ Sp[b'] ≫ i = y.left
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← hb]
    congr 2
    ext v
    change c v + b v - c v = b v
    ring
  have hd : d ≫ (x' * y') = x * y := by rw [MonObj.comp_mul, hd₁, hd₂]
  have hmt : m.comp t = squareZeroSum I hI ra rb := by
    ext v
    change (squareZeroFirst I).comp t v + (squareZeroSecond I).comp t v -
      (squareZeroThird I).comp t v = a v + b v - c v
    rw [hta, htb, htc]
  change Sp[squareZeroSum I hI ra rb] ≫ i = _
  rw [← hmt, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ht]
  exact congrArg Over.Hom.left hd

include hi₀ in
set_option backward.isDefEq.respectTransparency false in
private theorem chart_power (x : overRing r ⟶ G)
    (hx : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1)
    {a : A →+* R} (ha : Sp[a] ≫ i = x.left) (hI : I ^ 2 = ⊥) (n : ℕ) :
    Sp[squareZeroMix I hI (n : R) (chart_coordinates_reduce G i a₀ hi₀ r I x ha hx)] ≫ i =
      (x ^ n).left := by
  let c := r.comp a₀
  let h := chart_coordinates_reduce G i a₀ hi₀ r I x ha hx
  change Sp[squareZeroMix I hI (n : R) h] ≫ i = (x ^ n).left
  induction n with
  | zero =>
    rw [pow_zero]
    have hz : squareZeroMix I hI (0 : R) h = c := by
      ext v
      change c v + 0 * (a v - c v) = c v
      simp
    simpa only [Nat.cast_zero, hz] using unit_coordinate G i a₀ hi₀ r
  | succ n ih =>
    have hnx : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x ^ n = 1 := by
      rw [MonObj.comp_pow, hx, one_pow]
    let hn := chart_coordinates_reduce G i a₀ hi₀ r I (x ^ n) ih hnx
    have hm : squareZeroMix I hI ((n + 1 : ℕ) : R) h =
        squareZeroSum I hI hn h := by
      ext v
      change c v + ((n + 1 : ℕ) : R) * (a v - c v) =
        (c v + (n : R) * (a v - c v)) + a v - c v
      rw [Nat.cast_succ]
      ring
    rw [hm, pow_succ]
    exact chart_multiplication G i a₀ hi₀ r I (x ^ n) x hnx hx ih ha hI

include hi₀ in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem existsUnique_power_in_chart (hI : I ^ 2 = ⊥) (n : ℕ)
    (hn : IsUnit (n : R)) (z : overRing r ⟶ G)
    (hz : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ z = 1) :
    ∃! x : overRing r ⟶ G,
      overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1 ∧ x ^ n = z := by
  let c := r.comp a₀
  obtain ⟨a, ha⟩ := exists_chart_coordinate G i a₀ hi₀ r I z hz hI
  let haI := chart_coordinates_reduce G i a₀ hi₀ r I z ha hz
  obtain ⟨s, hs⟩ := hn.exists_right_inv
  let b := squareZeroMix I hI s haI
  let p := (Spec.preimage (i ≫ G.hom)).hom
  have hp : Sp[p] = i ≫ G.hom := Spec.map_preimage _
  have haP := chart_coordinate_over_base G i r p hp z a ha
  have hcP := chart_coordinate_over_base G i r p hp 1 c (unit_coordinate G i a₀ hi₀ r)
  have hbP : b.comp p = r := by
    ext v
    change c (p v) + s * (a (p v) - c (p v)) = r v
    have hAv : a (p v) = r v := DFunLike.congr_fun haP v
    have hCv : c (p v) = r v := DFunLike.congr_fun hcP v
    rw [hAv, hCv, sub_self, mul_zero, add_zero]
  let x := chartPoint G i r p hp b hbP
  have hxb : Sp[b] ≫ i = x.left := rfl
  have hbI : (Ideal.Quotient.mk I).comp b = (Ideal.Quotient.mk I).comp c := by
    ext v
    change Ideal.Quotient.mk I (c v + s * (a v - c v)) = Ideal.Quotient.mk I (c v)
    have h := DFunLike.congr_fun haI v
    change Ideal.Quotient.mk I (a v) = Ideal.Quotient.mk I (c v) at h
    rw [map_add, map_mul, map_sub, h, sub_self, mul_zero, add_zero]
  have hxr : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1 := by
    apply Over.OverMorphism.ext
    change Sp[Ideal.Quotient.mk I] ≫ (Sp[b] ≫ i) = _
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hbI]
    exact unit_coordinate G i a₀ hi₀ ((Ideal.Quotient.mk I).comp r)
  let hxI := chart_coordinates_reduce G i a₀ hi₀ r I x hxb hxr
  have hPow : x ^ n = z := by
    apply Over.OverMorphism.ext
    rw [← chart_power G i a₀ hi₀ r I x hxr hxb hI n, ← ha]
    have he : squareZeroMix I hI (n : R) hxI = a := by
      ext v
      change c v + (n : R) * ((c v + s * (a v - c v)) - c v) = a v
      rw [add_sub_cancel_left, ← _root_.mul_assoc, hs, _root_.one_mul, add_sub_cancel]
    change Sp[squareZeroMix I hI (n : R) hxI] ≫ i = _
    rw [he]
  refine ⟨x, ⟨hxr, hPow⟩, ?_⟩
  intro y hy
  obtain ⟨t, ht⟩ := exists_chart_coordinate G i a₀ hi₀ r I y hy.1 hI
  let hyI := chart_coordinates_reduce G i a₀ hi₀ r I y ht hy.1
  have htPow : squareZeroMix I hI (n : R) hyI = squareZeroMix I hI (n : R) hxI := by
    apply eq_of_comp_chart i
    rw [chart_power G i a₀ hi₀ r I y hy.1 ht hI n, chart_power G i a₀ hi₀ r I x hxr hxb hI n,
      hy.2, hPow]
  have het : t = b := by
    ext v
    have he := DFunLike.congr_fun htPow v
    change c v + (n : R) * (t v - c v) = c v + (n : R) * (b v - c v) at he
    have he' := congrArg (fun z : R => s * z) (add_left_cancel he)
    rw [← _root_.mul_assoc, ← _root_.mul_assoc, mul_comm s (n : R), hs, _root_.one_mul, _root_.one_mul] at he'
    exact sub_left_inj.mp he'
  exact Over.OverMorphism.ext (by rw [← ht, het, hxb])

end Scheme

section Etale

variable {k : Type u} [CommRing k] [IsLocalRing k]
variable (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

local notation "Sp[" a "]" => Spec.map (CommRingCat.ofHom a)

set_option backward.isDefEq.respectTransparency false in
private theorem existsUnique_power_in_firstOrder_kernel {R : Type u} [CommRing R]
    (r : k →+* R) (I : Ideal R) (hI : I ^ 2 = ⊥) (n : ℕ) (hn : IsUnit (n : R))
    (z : overRing r ⟶ G) (hz : overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ z = 1) :
    ∃! x : overRing r ⟶ G,
      overRingMap (r := r) (Ideal.Quotient.mk I) rfl ≫ x = 1 ∧ x ^ n = z := by
  let b : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  let e : Spec (CommRingCat.of k) ⟶ G.left := (η[G]).left
  obtain ⟨W, hW, hb, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp G.left.isBasis_affineOpens
    (U := ⊤) (x := e b) trivial
  have hRange : Set.range e ⊆ Set.range hW.fromSpec := by
    rw [hW.range_fromSpec]
    rintro _ ⟨s, rfl⟩
    have ht : e ⁻¹ᵁ W = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem e hb
    change s ∈ e ⁻¹ᵁ W
    rw [ht]
    trivial
  obtain ⟨a₀, ha₀⟩ := exists_coordinate_of_range hW.fromSpec e hRange
  exact existsUnique_power_in_chart G hW.fromSpec a₀ ha₀ r I hI n hn z hz

variable [IsCommMonObj G] [Smooth G.hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
private theorem formallyEtale_power_restrict (n : ℕ) (hn : IsUnit (n : k))
    (U V : G.left.Opens) (hV : IsAffineOpen V) (e : V ≤ ((𝟙 G) ^ n).left ⁻¹ᵁ U) :
    FormallyEtale (((𝟙 G) ^ n).left.resLE U V e) := by
  rw [formallyEtale_iff_existsUnique_lift_quotient]
  intro R I hI x y hxy
  let j := Sp[Ideal.Quotient.mk I]
  let f := (𝟙 G) ^ n
  let fV := f.left.resLE U V e
  have hrestr : fV ≫ U.ι = V.ι ≫ f.left := Scheme.Hom.resLE_comp_ι _ _
  let xG := x ≫ V.ι
  let yG := y ≫ U.ι
  have hxyG : xG ≫ f.left = j ≫ yG := by
    change (x ≫ V.ι) ≫ f.left = j ≫ y ≫ U.ι
    rw [Category.assoc, ← hrestr, ← Category.assoc, hxy, Category.assoc]
  let r := (Spec.preimage (yG ≫ G.hom)).hom
  have hr : Sp[r] = yG ≫ G.hom := Spec.map_preimage _
  let j' := overRingMap (r := r) (Ideal.Quotient.mk I) rfl
  have hxBase : xG ≫ G.hom = Sp[(Ideal.Quotient.mk I).comp r] := by
    rw [← Over.w f, ← Category.assoc, hxyG, Category.assoc, ← hr, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  let y' : overRing r ⟶ G := Over.homMk yG hr.symm
  let x' : overRing ((Ideal.Quotient.mk I).comp r) ⟶ G := Over.homMk xG hxBase
  have hPower (S : Type u) [CommRing S] (s : k →+* S) (t : overRing s ⟶ G) :
      t ^ n = t ≫ f := by simp only [f, MonObj.comp_pow, Category.comp_id]
  have hxy' : x' ^ n = j' ≫ y' := by
    rw [hPower]
    exact Over.OverMorphism.ext hxyG
  have hThick : IsFirstOrderThickening j := by
    change IsFirstOrderThickening (Sp[Ideal.Quotient.mk I])
    exact IsFirstOrderThickening.SpecMap_quotient_mk (B := R) hI
  have hAff : IsAffine V.toScheme := hV
  have hSm : Smooth (V.ι ≫ G.hom) := inferInstance
  have hFs : FormallySmooth (V.ι ≫ G.hom) := inferInstance
  obtain ⟨zV, hzV, hzBase⟩ := FormallySmooth.exists_lift (f := V.ι ≫ G.hom) j x (Sp[r])
    (by rw [← Category.assoc, hxBase, CommRingCat.ofHom_comp, Spec.map_comp])
  let z : overRing r ⟶ G := Over.homMk (zV ≫ V.ι) (by rw [Category.assoc, hzBase]; rfl)
  have hz : j' ≫ z = x' := Over.OverMorphism.ext (by
    change j ≫ zV ≫ V.ι = x ≫ V.ι
    rw [← Category.assoc, hzV])
  let w := y' / z ^ n
  have hw : j' ≫ w = 1 := by
    change j' ≫ (y' / z ^ n) = 1
    rw [GrpObj.comp_div, MonObj.comp_pow, hz, hxy']
    exact div_self' _
  have hnR : IsUnit (n : R) := by simpa only [map_natCast] using hn.map r
  obtain ⟨d, hd, hUnique⟩ := existsUnique_power_in_firstOrder_kernel G r I hI n hnR w hw
  let l := d * z
  have hlRed : j' ≫ l = x' := by
    change j' ≫ (d * z) = x'
    rw [MonObj.comp_mul, hd.1, hz, _root_.one_mul]
  have hlPow : l ^ n = y' := by
    change (d * z) ^ n = y'
    rw [mul_pow, hd.2]
    exact div_mul_cancel y' (z ^ n)
  have hRange : Set.range l.left ⊆ Set.range V.ι := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨v₀, rfl⟩ := j.surjective v
    have h := congrArg Over.Hom.left hlRed
    change j ≫ l.left = xG at h
    have hv : l.left (j v₀) = xG v₀ :=
      congrArg (fun f : Spec (CommRingCat.of (R ⧸ I)) ⟶ G.left => f v₀) h
    rw [hv]
    exact ⟨x v₀, rfl⟩
  let lV := IsOpenImmersion.lift V.ι l.left hRange
  have hlV : lV ≫ V.ι = l.left := IsOpenImmersion.lift_fac _ _ _
  have hlVRed : j ≫ lV = x := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hlV]
    exact congrArg Over.Hom.left hlRed
  have hlVPow : lV ≫ fV = y := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, hrestr, ← Category.assoc, hlV]
    rw [hPower] at hlPow
    exact congrArg Over.Hom.left hlPow
  refine ⟨lV, ⟨hlVRed, hlVPow⟩, ?_⟩
  intro l₂ hl₂
  have hl₂Pow : (l₂ ≫ V.ι) ≫ f.left = yG := by
    rw [Category.assoc, ← hrestr, ← Category.assoc, hl₂.2]
  have hl₂Base : (l₂ ≫ V.ι) ≫ G.hom = Sp[r] := by
    rw [← Over.w f, ← Category.assoc, hl₂Pow, hr]
  let l₂' : overRing r ⟶ G := Over.homMk (l₂ ≫ V.ι) hl₂Base
  have hl₂Red : j' ≫ l₂' = x' := Over.OverMorphism.ext (by
    change j ≫ l₂ ≫ V.ι = x ≫ V.ι
    rw [← Category.assoc, hl₂.1])
  have hl₂'Pow : l₂' ^ n = y' := by
    rw [hPower]
    exact Over.OverMorphism.ext hl₂Pow
  let d₂ := l₂' / z
  have hd₂ : j' ≫ d₂ = 1 ∧ d₂ ^ n = w := by
    constructor
    · change j' ≫ (l₂' / z) = 1
      rw [GrpObj.comp_div, hl₂Red, hz]
      exact div_self' _
    · change (l₂' / z) ^ n = y' / z ^ n
      rw [div_pow, hl₂'Pow]
  have hde : d₂ = d := hUnique d₂ hd₂
  have hle : l₂' = l := by
    change l₂' = d * z
    calc
      l₂' = d₂ * z := (div_mul_cancel l₂' z).symm
      _ = d * z := congrArg (· * z) hde
  apply (cancel_mono V.ι).mp
  rw [hlV]
  exact congrArg Over.Hom.left hle

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by an invertible integer on a smooth commutative group scheme
over a local ring is étale. -/
theorem etale_npow_groupScheme_localBase (n : ℕ) (hn : IsUnit (n : k)) :
    Etale ((𝟙 G) ^ n).left := by
  let f := ((𝟙 G) ^ n).left
  have hFp : LocallyOfFinitePresentation f := by
    have : LocallyOfFinitePresentation (f ≫ G.hom) := by
      change LocallyOfFinitePresentation (((𝟙 G) ^ n).left ≫ G.hom)
      rw [Over.w]
      infer_instance
    exact locallyOfFinitePresentation_of_comp f G.hom
  let : MorphismProperty.RespectsRight (@Etale : MorphismProperty Scheme) @IsOpenImmersion :=
    ⟨fun i hi f hf => by
      let : IsOpenImmersion i := hi
      let : Etale f := hf
      infer_instance⟩
  refine (IsZariskiLocalAtSource.iff_exists_resLE (P := @Etale)).mpr ?_
  intro x
  obtain ⟨U, hU, hxU, _⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp G.left.isBasis_affineOpens
    (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, e⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp G.left.isBasis_affineOpens
    (U := f ⁻¹ᵁ U) (x := x) hxU
  refine ⟨U, V, hxV, e, ?_⟩
  have hFe := formallyEtale_power_restrict G n hn U V hV e
  have hFpRes : LocallyOfFinitePresentation (f.resLE U V e) :=
    IsZariskiLocalAtSource.resLE e hFp
  exact etale_of_formallyEtale _

/-- If the group scheme is also proper, multiplication by an invertible integer over
the local base is finite. -/
theorem finite_npow_groupScheme_localBase [IsProper G.hom] (n : ℕ) (hn : IsUnit (n : k)) :
    IsFinite ((𝟙 G) ^ n).left := by
  let f := ((𝟙 G) ^ n).left
  have hEt : Etale f := etale_npow_groupScheme_localBase G n hn
  have hPr : IsProper (f ≫ G.hom) := by
    change IsProper (((𝟙 G) ^ n).left ≫ G.hom)
    rw [Over.w]
    infer_instance
  have hPf : IsProper f := IsProper.of_comp f G.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end Etale

/-- Multiplication by an integer invertible in the field is étale on a smooth
commutative group scheme. -/
theorem etale_npow_groupScheme {k : Type u} [Field k]
    (G : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    (n : ℕ) (hn : IsUnit (n : k)) : Etale ((𝟙 G) ^ n).left :=
  etale_npow_groupScheme_localBase G n hn

/-- For an abelian variety, the preceding étale multiplication map is also
surjective: its proper image is closed, its étale image is open, and it is nonempty. -/
theorem surjective_npow_abelianVariety {k : Type u} [Field k]
    (A : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : k)) :
    Surjective ((𝟙 A.toOver) ^ n).left := by
  let f := ((𝟙 A.toOver) ^ n).left
  have hEt : Etale f := etale_npow_groupScheme A.toOver n hn
  have hP : IsProper f := by
    have : IsProper (f ≫ A.toOver.hom) := by
      change IsProper (((𝟙 A.toOver) ^ n).left ≫ A.toOver.hom)
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ A.toOver.hom
  have hClopen : IsClopen (Set.range f) :=
    ⟨f.isClosedMap.isClosed_range, f.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hClopen.eq_univ ⟨_, A.zeroPoint, rfl⟩)⟩

/-- Multiplication by an integer invertible in the ground field is a finite
morphism on an abelian variety. -/
theorem finite_npow_abelianVariety {k : Type u} [Field k]
    (A : AbelianVariety k) (n : ℕ) (hn : IsUnit (n : k)) :
    IsFinite ((𝟙 A.toOver) ^ n).left := by
  let f := ((𝟙 A.toOver) ^ n).left
  have hEt : Etale f := etale_npow_groupScheme A.toOver n hn
  have hP : IsProper f := by
    have : IsProper (f ≫ A.toOver.hom) := by
      change IsProper (((𝟙 A.toOver) ^ n).left ≫ A.toOver.hom)
      rw [Over.w]
      infer_instance
    exact IsProper.of_comp _ A.toOver.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end
end GonalityDensity

#print axioms GonalityDensity.etale_npow_groupScheme_localBase
#print axioms GonalityDensity.finite_npow_groupScheme_localBase
#print axioms GonalityDensity.etale_npow_groupScheme
#print axioms GonalityDensity.surjective_npow_abelianVariety
#print axioms GonalityDensity.finite_npow_abelianVariety
