import IgusaPrimitiveChartSchemeTransition
import IgusaOrdinaryCongruence

/-! # Powers on the full kernel and its generator open -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonObj IgusaOrdinaryScheme

namespace IgusaChartAction

noncomputable section

universe u

variable {S : Scheme.{u}} (E : EllipticCurveGeom S)
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private instance primePowNeZero (r : ℕ) : NeZero (p ^ r) :=
  ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

private abbrev K (r : ℕ) := (levelKernel E p hS r).X

/-- The Verschiebung kernel is killed by its rank, also on points valued in nonreduced schemes. -/
theorem kernel_point_pow_eq_one (r : ℕ) {Z : Over S} (x : Z ⟶ K E p hS r) :
    x ^ (p ^ r) = 1 := by
  let f := (iterate E p hS r).hom
  have hf := iterate_isogenyOfDegree E p hS r
  have : IsFinite f.hom.hom.left := hf.isIsogeny.isFinite
  have : Flat f.hom.hom.left := hf.isIsogeny.flat
  have hi := GroupScheme.kernel_ι_pow_eq_one f hf.degree_eq
  apply (cancel_mono (kernel.ι f).hom.hom).mp
  rw [MonObj.pow_comp, MonObj.one_comp]
  rw [← MonObj.comp_pow, hi, MonObj.comp_one]

/-- Every homomorphism in the category of group objects commutes with powering on test points. -/
theorem comp_power {X Y : Grp (Over S)} (f : X ⟶ Y)
    {Z : Over S} (x : Z ⟶ X.X) (m : ℕ) :
    (x ^ m) ≫ f.hom.hom = (x ≫ f.hom.hom) ^ m :=
  MonObj.pow_comp _ _ _

/-- Powering by an exponent on the full Verschiebung kernel. -/
def kernelPower (r m : ℕ) : K E p hS r ⟶ K E p hS r :=
  (𝟙 (K E p hS r)) ^ m

@[simp] theorem comp_kernelPower (r m : ℕ) {Z : Over S} (x : Z ⟶ K E p hS r) :
    x ≫ kernelPower E p hS r m = x ^ m := by
  rw [kernelPower, MonObj.comp_pow, Category.comp_id]

theorem kernelPower_modEq (r : ℕ) {m k : ℕ} (h : m ≡ k [MOD p ^ r]) :
    kernelPower E p hS r m = kernelPower E p hS r k :=
  pow_eq_pow_of_modEq h (kernel_point_pow_eq_one E p hS r (𝟙 _))

theorem kernelPower_comp (r m k : ℕ) :
    kernelPower E p hS r m ≫ kernelPower E p hS r k = kernelPower E p hS r (m * k) := by
  rw [comp_kernelPower, kernelPower, ← pow_mul]
  rfl

private theorem val_one_modEq (r : ℕ) : (1 : ZMod (p ^ r)).val ≡ 1 [MOD p ^ r] :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)

private theorem val_mul_modEq (r : ℕ) (u v : ZMod (p ^ r)) :
    (u * v).val ≡ u.val * v.val [MOD p ^ r] :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)

/-- The unit action on the full Verschiebung kernel. -/
def kernelUnits (r : ℕ) : (ZMod (p ^ r))ˣ →* Aut (K E p hS r) where
  toFun u := .of {
    hom := kernelPower E p hS r u.val.val
    inv := kernelPower E p hS r u.inv.val
    hom_inv_id := by
      rw [kernelPower_comp, ← kernelPower_modEq E p hS r (val_mul_modEq p r u.val u.inv), u.val_inv,
        kernelPower_modEq E p hS r (val_one_modEq p r), kernelPower, pow_one]
    inv_hom_id := by
      rw [kernelPower_comp, ← kernelPower_modEq E p hS r (val_mul_modEq p r u.inv u.val), u.inv_val,
        kernelPower_modEq E p hS r (val_one_modEq p r), kernelPower, pow_one] }
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    change kernelPower E p hS r (1 : ZMod (p ^ r)).val = 𝟙 _
    rw [kernelPower_modEq E p hS r (val_one_modEq p r), kernelPower, pow_one]
  map_mul' u v := by
    apply Aut.ext
    apply Iso.ext
    change kernelPower E p hS r ((u * v).val.val) =
      kernelPower E p hS r v.val.val ≫ kernelPower E p hS r u.val.val
    rw [kernelPower_comp, Nat.mul_comm v.val.val u.val.val]
    exact kernelPower_modEq E p hS r (val_mul_modEq p r u.val v.val)

@[simp] theorem kernelUnits_hom (r : ℕ) (u : (ZMod (p ^ r))ˣ) :
    (kernelUnits E p hS r u).asIso.hom = kernelPower E p hS r u.val.val := rfl

@[simp] theorem kernelUnits_inv (r : ℕ) (u : (ZMod (p ^ r))ˣ) :
    (kernelUnits E p hS r u).asIso.inv = kernelPower E p hS r u.inv.val := rfl


private theorem smallerInclusion_power (n m : ℕ) :
    ((𝟙 (smallerKernel E p hS n).X : (smallerKernel E p hS n).X ⟶ _) ^ m) ≫
        (smallerInclusion E p hS n).hom.hom =
      (smallerInclusion E p hS n).hom.hom ≫ kernelPower E p hS (n + 1) m := by
  rw [MonObj.pow_comp, Category.id_comp, comp_kernelPower]

private theorem kernelPower_mapsTo_smaller (n m : ℕ) :
    Set.MapsTo (kernelPower E p hS (n + 1) m).left
      (Set.range (smallerInclusion E p hS n).hom.hom.left)
      (Set.range (smallerInclusion E p hS n).hom.hom.left) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨((𝟙 (smallerKernel E p hS n).X : (smallerKernel E p hS n).X ⟶ _) ^ m).left x, ?_⟩
  exact congrArg (fun t : (smallerKernel E p hS n).X ⟶ K E p hS (n + 1) ↦ t.left x)
    (smallerInclusion_power E p hS n m)

/-- The action of a unit on the full kernel preserves its open generator locus. -/
theorem kernelUnits_mapsTo_generator (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    Set.MapsTo (kernelUnits E p hS (n + 1) u).asIso.hom.left
      (generatorOpen E p hS n : Set (K E p hS (n + 1)).left)
      (generatorOpen E p hS n : Set (K E p hS (n + 1)).left) := by
  intro x hx hh
  have hi := kernelPower_mapsTo_smaller E p hS n u.inv.val hh
  rw [← kernelUnits_inv] at hi
  have he := congrArg (fun t : K E p hS (n + 1) ⟶ K E p hS (n + 1) ↦ t.left x)
    (kernelUnits E p hS (n + 1) u).asIso.hom_inv_id
  change (kernelUnits E p hS (n + 1) u).asIso.inv.left
    ((kernelUnits E p hS (n + 1) u).asIso.hom.left x) = x at he
  exact hx (he ▸ hi)

private abbrev generatorOver (n : ℕ) := Over.mk (generatorStructureMap E p hS n)

abbrev generatorIncl (n : ℕ) : generatorOver E p hS n ⟶ K E p hS (n + 1) :=
  Over.homMk (generatorOpen E p hS n).ι rfl

instance generatorIncl_mono (n : ℕ) : Mono (generatorIncl E p hS n) := by
  apply Over.mono_of_mono_left

/-- The restriction of a kernel unit to the open generator scheme, over the base. -/
def generatorUnit (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    generatorOver E p hS n ⟶ generatorOver E p hS n := by
  let j := generatorIncl E p hS n
  let f := (kernelUnits E p hS (n + 1) u).asIso.hom
  have h : Set.range (j ≫ f).left ⊆ Set.range (generatorOpen E p hS n).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact kernelUnits_mapsTo_generator E p hS n u x.property
  let a := IsOpenImmersion.lift (generatorOpen E p hS n).ι (j ≫ f).left h
  exact Over.homMk a (by
    change a ≫ ((generatorOpen E p hS n).ι ≫ (K E p hS (n + 1)).hom) = _
    dsimp only [a]
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w _)

@[reassoc] theorem generatorUnit_comp (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    generatorUnit E p hS n u ≫ generatorIncl E p hS n =
      generatorIncl E p hS n ≫ (kernelUnits E p hS (n + 1) u).asIso.hom := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac (generatorOpen E p hS n).ι _ _

/-- The unit action on the ordinary generator open, defined over any base. -/
def generatorUnits (n : ℕ) : (ZMod (p ^ (n + 1)))ˣ →* Aut (generatorOver E p hS n) := by
  let j := generatorIncl E p hS n
  let action := generatorUnit E p hS n
  have hone : action 1 = 𝟙 _ := by
    apply (cancel_mono j).mp
    rw [generatorUnit_comp, map_one, Aut.one_asIso, Iso.refl_hom, Category.comp_id, Category.id_comp]
  have hmul (u v) : action (u * v) = action v ≫ action u := by
    apply (cancel_mono j).mp
    rw [generatorUnit_comp, map_mul, Aut.mul_asIso, Iso.trans_hom, Category.assoc,
      generatorUnit_comp, ← Category.assoc, generatorUnit_comp_assoc, Category.assoc]
  refine { toFun := fun u ↦ .of { hom := action u, inv := action u⁻¹
                                  hom_inv_id := by rw [← hmul, inv_mul_cancel, hone]
                                  inv_hom_id := by rw [← hmul, mul_inv_cancel, hone] }
           map_one' := Aut.ext (Iso.ext hone)
           map_mul' := fun u v ↦ Aut.ext (Iso.ext (hmul u v)) }

@[simp] theorem generatorUnits_hom (n : ℕ) (u : (ZMod (p ^ (n + 1)))ˣ) :
    (generatorUnits E p hS n u).asIso.hom = generatorUnit E p hS n u := rfl


/-- Powering commutes with the actual forgetful homomorphism after reducing units. -/
theorem kernelUnits_forget (n : ℕ) (u : (ZMod (p ^ (n + 2)))ˣ) :
    (kernelUnits E p hS (n + 2) u).asIso.hom ≫ (forget E p hS (n + 1)).hom.hom =
      (forget E p hS (n + 1)).hom.hom ≫ (kernelUnits E p hS (n + 1)
        (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u)).asIso.hom := by
  let v := ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u
  let f := (forget E p hS (n + 1)).hom.hom
  have he : u.val.val ≡ v.val.val [MOD p ^ (n + 1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [ZMod.natCast_zmod_val]
    dsimp only [v]
    rw [ZMod.unitsMap_val, ← ZMod.natCast_zmod_val u.val,
      ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ (n + 1))), ZMod.val_natCast_of_lt (ZMod.val_lt _)]
  change ((𝟙 _ : K E p hS (n + 2) ⟶ _) ^ u.val.val) ≫ f =
    f ≫ kernelPower E p hS (n + 1) v.val.val
  rw [MonObj.pow_comp, Category.id_comp, comp_kernelPower]
  exact pow_eq_pow_of_modEq he (kernel_point_pow_eq_one E p hS (n + 1) f)

/-- An upper congruence unit acts trivially after forgetting one level. -/
theorem kernelUnits_forget_congruence (n : ℕ) (u : IgusaOrdinaryCongruence.transitionKernel p n) :
    (kernelUnits E p hS (n + 2) u.val).asIso.hom ≫ (forget E p hS (n + 1)).hom.hom =
      (forget E p hS (n + 1)).hom.hom := by
  rw [kernelUnits_forget, MonoidHom.mem_ker.mp u.property, map_one, Aut.one_asIso, Iso.refl_hom,
    Category.comp_id]

/-- At any point of full order, the powers of two units are equal only when the units agree. -/
theorem unit_eq_of_same_generator {Z : Over S} (r : ℕ) (x : Z ⟶ K E p hS r)
    (hx : orderOf x = p ^ r) (u v : (ZMod (p ^ r))ˣ)
    (he : x ≫ (kernelUnits E p hS r u).asIso.hom = x ≫ (kernelUnits E p hS r v).asIso.hom) :
    u = v := by
  simp only [kernelUnits_hom, comp_kernelPower, pow_eq_pow_iff_modEq, hx] at he
  apply Units.ext
  simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

/-- On an ordinary geometric fibre the action on the generator scheme is faithful. -/
theorem generatorUnits_injective (hOrd : IsGeometricallyOrdinary E p) (n : ℕ)
    {k : Type u} [Field k] [IsAlgClosed k] (a : Spec (.of k) ⟶ S)
    (x : Over.mk a ⟶ generatorOver E p hS n) :
    Function.Injective (generatorUnits E p hS n) := by
  let z := x ≫ generatorIncl E p hS n
  have hz : orderOf z = p ^ (n + 1) :=
    (mem_generatorOpen_iff_orderOf E p hS
      (step_etale_of_isGeometricallyOrdinary E p hS hOrd) a n z).mp
      (x.left (IsLocalRing.closedPoint k)).property
  intro u v huv
  apply unit_eq_of_same_generator E p hS (n + 1) z hz u v
  have h := congrArg (fun e : Aut (generatorOver E p hS n) ↦ e.asIso.hom) huv
  simpa only [z, Category.assoc, ← generatorUnit_comp, ← generatorUnits_hom] using
    congrArg (fun f ↦ x ≫ f ≫ generatorIncl E p hS n) h

end
end IgusaChartAction
