import DensityCubeCechComponents
import Mathlib.Data.Fin.VecNotation

/-! # Degree-zero and degree-one coordinates in the ordinary Čech complex -/

open CategoryTheory Limits Opposite TopologicalSpace
open TauCeti.CategoryTheory
open scoped Matrix

namespace GonalityDensity

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Type u} [CommRing R] {T : Type u} [TopologicalSpace T]
    {I : Type u} (U : I → Opens T) (P : (Opens T)ᵒᵖ ⥤ ModuleCat.{u} R)

local notation "C" => (cechComplexFunctor U).obj P

private theorem tupleComponent_congr {n : ℕ} {v w : Fin (n + 1) → I}
    (e : v = w) (V : Opens T) (hv : ∀ j, V ≤ U (v j)) (hw : ∀ j, V ≤ U (w j))
    (s : (C).X n) :
    cechTupleComponent U P v V hv s = cechTupleComponent U P w V hw s := by
  subst e
  rfl

/-- The value of a degree-zero cochain on one member of the cover. -/
def cechZeroComponent (s : (C).X 0) (a : I) : P.obj (op (U a)) :=
  cechTupleComponent U P ![a] (U a) (fun i ↦ by fin_cases i; exact le_rfl) s

/-- The value of a degree-one cochain on an ordered pair of members of the cover. -/
def cechOneComponent (s : (C).X 1) (a b : I) : P.obj (op (U a ⊓ U b)) :=
  cechTupleComponent U P ![a, b] (U a ⊓ U b)
    (fun i ↦ by fin_cases i <;> first | exact inf_le_left | exact inf_le_right) s

/-- The component of a degree-zero coboundary is the difference of the two sections. -/
theorem cechOneComponent_d (s : (C).X 0) (a b : I) :
    cechOneComponent U P (((C).d 0 1).hom s) a b =
      (P.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op).hom (cechZeroComponent U P s b) -
      (P.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op).hom (cechZeroComponent U P s a) := by
  let t : Fin 2 → I := ![a, b]
  let W := U a ⊓ U b
  have hW (i : Fin 2) : W ≤ U (t i) := by
    fin_cases i <;> first | exact inf_le_left | exact inf_le_right
  change cechTupleComponent U P t W hW (((C).d 0 1).hom s) = _
  rw [cechTupleComponent_d, Fin.sum_univ_two]
  have h₀ : t ∘ (0 : Fin 2).succAbove = ![b] := by
    funext j
    fin_cases j
    rfl
  have h₁ : t ∘ (1 : Fin 2).succAbove = ![a] := by
    funext j
    fin_cases j
    rfl
  have h₀' :
      cechTupleComponent U P (t ∘ (0 : Fin 2).succAbove) W (fun j ↦ hW ((0 : Fin 2).succAbove j)) s =
        (P.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op).hom (cechZeroComponent U P s b) := by
    refine (tupleComponent_congr U P h₀ W _ (fun j ↦ ?_) s).trans ?_
    · fin_cases j
      exact inf_le_right
    · exact (cechTupleComponent_restrict U P ![b] (fun j ↦ by fin_cases j; exact le_rfl) inf_le_right s).symm
  have h₁' :
      cechTupleComponent U P (t ∘ (1 : Fin 2).succAbove) W (fun j ↦ hW ((1 : Fin 2).succAbove j)) s =
        (P.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op).hom (cechZeroComponent U P s a) := by
    refine (tupleComponent_congr U P h₁ W _ (fun j ↦ ?_) s).trans ?_
    · fin_cases j
      exact inf_le_left
    · exact (cechTupleComponent_restrict U P ![a] (fun j ↦ by fin_cases j; exact le_rfl) inf_le_left s).symm
  rw [h₀', h₁']
  simp [sub_eq_add_neg]

set_option maxHeartbeats 1450000 in
/-- A degree-one cocycle has the usual additive compatibility on every ordered triple. -/
theorem cechOneComponent_cocycle (s : (C).X 1) (hs : ((C).d 1 2).hom s = 0) (a b c : I) :
    let V := U a ⊓ U b ⊓ U c
    (P.map (homOfLE (inf_le_left : V ≤ U a ⊓ U b)).op).hom (cechOneComponent U P s a b) +
      (P.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        V ≤ U b ⊓ U c)).op).hom (cechOneComponent U P s b c) =
      (P.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        V ≤ U a ⊓ U c)).op).hom (cechOneComponent U P s a c) := by
  dsimp only
  let t : Fin 3 → I := ![a, b, c]
  let W := U a ⊓ U b ⊓ U c
  have hW (i : Fin 3) : W ≤ U (t i) := by
    fin_cases i
    · exact inf_le_left.trans inf_le_left
    · exact inf_le_left.trans inf_le_right
    · exact inf_le_right
  have hd := cechTupleComponent_d U P 1 t W hW s
  have hzero : cechTupleComponent U P t W hW (((C).d 1 2).hom s) = 0 := by
    rw [hs, cechTupleComponent]
    exact map_zero _
  rw [hzero, Fin.sum_univ_three] at hd
  have h₀ : t ∘ (0 : Fin 3).succAbove = ![b, c] := by funext j; fin_cases j <;> rfl
  have h₁ : t ∘ (1 : Fin 3).succAbove = ![a, c] := by funext j; fin_cases j <;> rfl
  have h₂ : t ∘ (2 : Fin 3).succAbove = ![a, b] := by funext j; fin_cases j <;> rfl
  have hTerm (i : Fin 3) (l r : I) (h : t ∘ i.succAbove = ![l, r])
      (hr : W ≤ U l ⊓ U r) :
      cechTupleComponent U P (t ∘ i.succAbove) W (fun j ↦ hW (i.succAbove j)) s =
        (P.map (homOfLE hr).op).hom (cechOneComponent U P s l r) := by
    have hr' (j : Fin 2) : U l ⊓ U r ≤ U (![l,r] j) := by
      fin_cases j <;> first | exact inf_le_left | exact inf_le_right
    exact (tupleComponent_congr U P h W _ (fun j ↦ hr.trans (hr' j)) s).trans
      (cechTupleComponent_restrict U P ![l,r] hr' hr s).symm
  rw [hTerm 0 b c h₀ (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
    hTerm 1 a c h₁ (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
    hTerm 2 a b h₂ inf_le_left] at hd
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
    neg_mul_neg, one_mul, one_zsmul, neg_zsmul] at hd
  rw [eq_comm] at hd
  apply sub_eq_zero.mp
  convert hd using 1
  abel

/-- Degree-one cochains are determined by the components on ordered pairs. -/
theorem cechOneComponent_ext (x y : (C).X 1)
    (h : ∀ a b, cechOneComponent U P x a b = cechOneComponent U P y a b) : x = y := by
  apply cechTupleComponent_ext U P
  intro t
  let V := ∏ᶜ fun j ↦ U (t j)
  have hV (j : Fin 2) : V ≤ U (t j) := leOfHom (Pi.π _ j)
  let a := t 0
  let b := t 1
  have ht : t = ![a,b] := by funext j; fin_cases j <;> rfl
  have hV' : V ≤ U a ⊓ U b := le_inf (hV 0) (hV 1)
  have hPair (j : Fin 2) : U a ⊓ U b ≤ U (![a,b] j) := by
    fin_cases j <;> first | exact inf_le_left | exact inf_le_right
  have hCmp (s : (C).X 1) :
      cechTupleComponent U P t V hV s =
        (P.map (homOfLE hV').op).hom (cechOneComponent U P s a b) :=
    (tupleComponent_congr U P ht V hV (fun j ↦ hV'.trans (hPair j)) s).trans
      (cechTupleComponent_restrict U P ![a,b] hPair hV' s).symm
  exact (hCmp x).trans ((congrArg (fun z ↦ (P.map (homOfLE hV').op).hom z) (h a b)).trans
    (hCmp y).symm)

/-- A family of sections on the members of the cover gives a degree-zero cochain. -/
def cechZeroOfFamily (s : ∀ a, P.obj (op (U a))) : (C).X 0 :=
  let Z (t : Fin 1 → I) := P.obj (op (∏ᶜ fun j ↦ U (t j)))
  let e := cechXIso U P 0 ≪≫ ModuleCat.piIsoPi Z
  e.inv.hom (fun t ↦ (P.map (Pi.π (fun j ↦ U (t j)) 0).op).hom (s (t 0)))

/-- The degree-zero cochain of a family has the specified section on each open. -/
theorem cechZeroComponent_ofFamily (s : ∀ a, P.obj (op (U a))) (a : I) :
    cechZeroComponent U P (cechZeroOfFamily U P s) a = s a := by
  let t : Fin 1 → I := ![a]
  let Z (k : Fin 1 → I) := P.obj (op (∏ᶜ fun j ↦ U (k j)))
  let e := cechXIso U P 0 ≪≫ ModuleCat.piIsoPi Z
  let z : ∀ k, Z k := fun k ↦ (P.map (Pi.π (fun j ↦ U (k j)) 0).op).hom (s (k 0))
  have h₀ : (cechXIso U P 0).inv ≫ (Pi.π Z t : (C).X 0 ⟶ _) = Pi.π Z t := by
    have hh : (cechXIso U P 0).hom ≫ Pi.π Z t = (Pi.π Z t : (C).X 0 ⟶ _) := cechXIso_hom_π U P 0 t
    exact (congrArg ((cechXIso U P 0).inv ≫ ·) hh.symm).trans
      ((cechXIso U P 0).inv_hom_id_assoc _)
  have he : e.inv ≫ (Pi.π Z t : (C).X 0 ⟶ _) = ModuleCat.ofHom (LinearMap.proj t) := by
    change ((ModuleCat.piIsoPi Z).inv ≫ (cechXIso U P 0).inv) ≫ _ = _
    rw [Category.assoc, h₀, ModuleCat.piIsoPi_inv_kernel_ι]
  have hproj : (Pi.π Z t : (C).X 0 ⟶ _).hom ((cechZeroOfFamily U P s)) = z t :=
    congrArg (fun m : ModuleCat.of R (∀ k, Z k) ⟶ Z t ↦ m.hom z) he
  let g : U a ⟶ ∏ᶜ fun j ↦ U (t j) := Pi.lift fun j ↦ homOfLE (by fin_cases j; exact le_rfl)
  have hi : g ≫ Pi.π (fun j ↦ U (t j)) 0 = 𝟙 (U a) := Subsingleton.elim _ _
  change (P.map g.op).hom ((Pi.π Z t : (C).X 0 ⟶ _).hom (cechZeroOfFamily U P s)) = _
  rw [hproj]
  change (P.map g.op).hom ((P.map (Pi.π (fun j ↦ U (t j)) 0).op).hom (s a)) = _
  rw [← ModuleCat.comp_apply, ← P.map_comp]
  have hOpp : (Pi.π (fun j ↦ U (t j)) 0).op ≫ g.op = 𝟙 (op (U a)) := by
    rw [← op_comp, hi, op_id]
  exact (congrArg (fun i : op (U a) ⟶ op (U a) ↦ (P.map i).hom (s a)) hOpp).trans
    (by rw [P.map_id]; rfl)

#print axioms cechZeroComponent_ofFamily
#print axioms cechOneComponent_d
#print axioms cechOneComponent_cocycle
#print axioms cechOneComponent_ext

end
end GonalityDensity
