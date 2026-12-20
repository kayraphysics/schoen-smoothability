import SchoenSmoothability.Homological
import SchoenSmoothability.Local

/-!
# The deduction of the main theorems from explicitly listed geometric inputs

**Read this first.** Mathlib does not contain the deformation theory of complex spaces,
Serre duality on curves, or the residue sequence of a divisor on a surface. The facts of
that kind which the paper uses are *hypotheses* here. They are the fields of the
structures `SurfaceInputs`, `CechInputs`, `DeformationInputs` and `CubicInputs`. Lean checks that the conclusions follow
from them. Lean does not check the fields themselves, and it does not check that the surface
`V = Y ∪ (C × C)` satisfies them. That is done in the paper.

So the theorems below are conditional, not a full formalization. The setting is a smooth
surface `Y` and a curve `C ⊂ Y` such that `K_Y` is trivial on `C`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace SchoenSmoothability

universe w v u w' v' u'

/-- Inputs about the curve `C` and the surface `S = C × C`.
`𝒞` stands for `O_C`-modules and `𝒮` for `O_S`-modules. -/
structure SurfaceInputs (𝒞 : Type u) [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞] [HasExt.{w} 𝒞]
    (𝒮 : Type u') [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮] where
  /-- the structure sheaf of `C` -/
  OC : 𝒞
  /-- the sequence `0 → T_C → T_Y|_C → N_{C/Y} → 0` -/
  E : ShortComplex 𝒞
  hE : E.ShortExact
  /-- the structure sheaf of `S` -/
  OS : 𝒮
  /-- the sequence `0 → T_S → T_S(Δ) → T_S(Δ)|_Δ → 0` -/
  P : ShortComplex 𝒮
  hP : P.ShortExact
  /-- the residue sequence `0 → ω_S → ω_S(Δ) → ω_Δ → 0` -/
  W : ShortComplex 𝒮
  hW : W.ShortExact
  /-- `H¹(Δ, ω_Δ)` is one-dimensional -/
  h1 : Module.finrank ℂ (Ext OS W.X₃ 1) = 1
  /-- `H²(S, ω_S)` is one-dimensional -/
  h2 : Module.finrank ℂ (Ext OS W.X₁ 2) = 1
  /-- `H²(S, ω_S(Δ)) = 0`, dual to `H⁰(S, O_S(-Δ)) = 0` -/
  vanish : ∀ a : Ext OS W.X₂ 2, a = 0
  /-- the polar class `ι τ(e)` in `H¹(Δ, T_S(Δ)|_Δ)` -/
  polar : Ext OS P.X₃ 1
  /-- `H⁰(C, K²)` -/
  Quad : Type
  /-- the map of sequences `ψ` attached to `F ∈ H⁰(C, K²)` and `G ∈ H⁰(C, K)` -/
  psi : Quad → (E.X₁ ⟶ OC) → (P ⟶ W)
  /-- the pairing `(a, F) ↦ tr (a · F)` on `H¹(C, K⁻¹) × H⁰(C, K²)` -/
  pair : Ext E.X₃ OC 1 → Quad → ℂ
  /-- Serre duality on `C`: the pairing detects non-zero classes -/
  serre : ∀ a : Ext E.X₃ OC 1, a ≠ 0 → ∃ F, pair a F ≠ 0
  /-- the residue computation: `ψ_* ι τ(e) = c (e · F · G)` with `c ≠ 0`. Only the resulting
  implication between the two non-vanishing statements is used. -/
  residue : ∀ F G, pair (hE.extClass.comp (Ext.mk₀ G) (add_zero 1)) F ≠ 0 →
    polar.comp (Ext.mk₀ (psi F G).τ₃) (add_zero 1) ≠ 0

section Surface

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞] [HasExt.{w} 𝒞]
  {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]

/-- **Proposition 6.2.** If the image of the polar class under the connecting map
`H¹(Δ, T_S(Δ)|_Δ) → H²(S, T_S)` is zero, then every `G ∈ H⁰(C, K) = Hom(T_C, O_C)` extends
to `T_Y|_C`, that is, every holomorphic 1-form on `C` lifts to a section of `Ω¹_Y|_C`. -/
theorem SurfaceInputs.forms_lift (I : SurfaceInputs 𝒞 𝒮)
    (h0 : I.polar.comp I.hP.extClass (by norm_num : 1 + 1 = 2) = 0) (G : I.E.X₁ ⟶ I.OC) :
    ∃ G' : I.E.X₂ ⟶ I.OC, I.E.f ≫ G' = G := by
  apply extends_of_comp_eq_zero I.hE G
  by_contra hG
  obtain ⟨F, hF⟩ := I.serre _ hG
  exact connecting_ne_zero_of_map ℂ I.hP I.hW (I.psi F G) I.polar I.h1 I.h2 I.vanish
    (I.residue F G hF) h0

end Surface

/-- Inputs about Čech cohomology on `S`: cocycles for a fixed cover, their classes, and the
compatibility of classes with the map `T_S(Δ) → T_S(Δ)|_Δ`. -/
structure CechInputs {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞]
    [HasExt.{w} 𝒞] {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
    (I : SurfaceInputs 𝒞 𝒮) where
  /-- cocycles with values in `T_S(Δ)` -/
  Z : Type
  /-- cocycles with values in `T_S(Δ)|_Δ` -/
  ZΔ : Type
  /-- restriction to `Δ`, that is, the polar part -/
  res : Z → ZΔ
  /-- the class in `H¹(S, T_S(Δ))` -/
  cl : Z → Ext I.OS I.P.X₂ 1
  /-- the class in `H¹(Δ, T_S(Δ)|_Δ)` -/
  clΔ : ZΔ → Ext I.OS I.P.X₃ 1
  cl_res : ∀ c, clΔ (res c) = (cl c).comp (Ext.mk₀ I.P.g) (add_zero 1)

/-- Inputs about the deformations of `V` over `D_k = Spec ℂ[t]/(t^(k+1))`. -/
structure DeformationInputs {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞]
    [HasExt.{w} 𝒞] {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
    {I : SurfaceInputs 𝒞 𝒮} (H : CechInputs I) where
  /-- flat deformations of `V` over `D_k` -/
  Def : ℕ → Type
  /-- restriction from `D_{k+1}` to `D_k` -/
  restrict : ∀ {k}, Def (k + 1) → Def k
  /-- local triviality -/
  LocallyTrivial : ∀ {k}, Def k → Prop
  /-- over the point `D_0` there is nothing to deform -/
  zero : ∀ v : Def 0, LocallyTrivial v
  /-- the class `τ(𝒱) ∈ H⁰(C, N_{C/Y} ⊗ N_{Δ/S}) = ℂ` of Proposition 3.1 -/
  tau : ∀ {k}, Def (k + 1) → ℂ
  /-- Proposition 3.1 (iii) -/
  trivial_of_tau : ∀ {k} (v : Def (k + 1)), LocallyTrivial (restrict v) → tau v = 0 →
    LocallyTrivial v
  /-- the cocycle (5.1), `- h_i β_ij ∂_{z_j} ⊗ 1/x_i` -/
  pole : ∀ {k}, Def (k + 1) → H.ZΔ
  /-- Proposition 5.1, first part: comparison with a deformation of `S` gives a cocycle of
  vector fields with at most a simple pole along `Δ`, and its polar part is the cocycle (5.1).
  The algebra behind this is proved in `Local.lean`; the existence of the comparison
  deformation and of the charts (Lemmas 4.1, 4.2 and Proposition 3.1 (i)) is assumed. -/
  kappa : ∀ {k} (v : Def (k + 1)), LocallyTrivial (restrict v) → tau v ≠ 0 →
    ∃ κ : H.Z, H.res κ = pole v
  /-- Proposition 5.1, second part: comparison with the extension class. The cocycle (5.1)
  represents `- τ(𝒱) · ι(e)`. -/
  cl_pole : ∀ {k} (v : Def (k + 1)), LocallyTrivial (restrict v) → tau v ≠ 0 →
    H.clΔ (pole v) = -(tau v • I.polar)

/-- Inputs for the splitting in genus at least `3`: Serre duality between `H¹(C, K⁻²)` and
`H⁰(C, K³)`, and Lemma 6.3. -/
structure CubicInputs {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞]
    [HasExt.{w} 𝒞] {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
    (I : SurfaceInputs 𝒞 𝒮) where
  /-- `H⁰(C, K³)` -/
  Cub : Type
  [grp : AddCommGroup Cub]
  /-- the product `H⁰(C, K²) × H⁰(C, K) → H⁰(C, K³)` -/
  prod : I.Quad → (I.E.X₁ ⟶ I.OC) → Cub
  /-- the pairing `(a, H) ↦ tr (a · H)` on `H¹(C, K⁻²) × H⁰(C, K³)` -/
  pair₃ : Ext I.E.X₃ I.E.X₁ 1 → Cub →+ ℂ
  /-- the two pairings are compatible: `tr (a · (F G)) = tr ((a · G) · F)` -/
  pair_prod : ∀ a F G, pair₃ a (prod F G) = I.pair (a.comp (Ext.mk₀ G) (add_zero 1)) F
  /-- `tr (0 · F) = 0` -/
  pair_zero : ∀ F, I.pair 0 F = 0
  /-- Serre duality: the pairing detects non-zero classes -/
  serre₃ : ∀ a : Ext I.E.X₃ I.E.X₁ 1, a ≠ 0 → ∃ c, pair₃ a c ≠ 0
  /-- Lemma 6.3, which needs `g ≥ 3`: products span `H⁰(C, K³)` -/
  span : AddSubgroup.closure {c | ∃ F G, prod F G = c} = ⊤

attribute [instance] CubicInputs.grp

section Conclusion

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞] [HasExt.{w} 𝒞]
  {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
  {I : SurfaceInputs 𝒞 𝒮} {H : CechInputs I}

/-- **Proposition 5.1**, derived from its two parts: if `τ(𝒱) ≠ 0`, then the polar class lifts
to `H¹(S, T_S(Δ))`. -/
theorem DeformationInputs.lift_of_tau (J : DeformationInputs H) {k : ℕ} (v : J.Def (k + 1))
    (hv : J.LocallyTrivial (J.restrict v)) (ht : J.tau v ≠ 0) :
    ∃ y : Ext I.OS I.P.X₂ 1, y.comp (Ext.mk₀ I.P.g) (add_zero 1) = I.polar := by
  obtain ⟨κ, hκ⟩ := J.kappa v hv ht
  refine ⟨(-(J.tau v)⁻¹) • H.cl κ, ?_⟩
  rw [Ext.smul_comp, ← H.cl_res, hκ, J.cl_pole v hv ht, neg_smul, smul_neg, neg_neg, smul_smul,
    inv_mul_cancel₀ ht, one_smul]

/-- **Theorem 1.2 (ii), conditional on the listed inputs.** If `V` has a deformation over
some `D_k` that is not locally trivial, then every holomorphic 1-form on `C` lifts to a
section of `Ω¹_Y|_C`. -/
theorem DeformationInputs.forms_lift_of_not_locally_trivial (J : DeformationInputs H) :
    ∀ {k : ℕ} (v : J.Def k), ¬ J.LocallyTrivial v →
      ∀ G : I.E.X₁ ⟶ I.OC, ∃ G' : I.E.X₂ ⟶ I.OC, I.E.f ≫ G' = G
  | 0, v, h => absurd (J.zero v) h
  | _ + 1, v, h => by
    by_cases hv : J.LocallyTrivial (J.restrict v)
    · have ht : J.tau v ≠ 0 := fun ht => h (J.trivial_of_tau v hv ht)
      exact I.forms_lift (connecting_eq_zero_of_lift I.hP I.polar (J.lift_of_tau v hv ht))
    · exact J.forms_lift_of_not_locally_trivial (J.restrict v) hv

/-- **Theorem 1.1 (a), conditional on the listed inputs.** Suppose that the middle term of
the normal sequence is trivial of rank two (the tangent bundle of an abelian surface), that
`H⁰(C, O_C) = ℂ`, and that `h⁰(C, K) ≥ 3`. Then every deformation of `V` over every `D_k` is
locally trivial. -/
theorem DeformationInputs.locally_trivial_of_abelian (J : DeformationInputs H)
    (triv : I.E.X₂ ≅ I.OC ⊞ I.OC) (end_OC : Module.finrank ℂ (I.OC ⟶ I.OC) = 1)
    (hg : 3 ≤ Module.finrank ℂ (I.E.X₁ ⟶ I.OC)) {k : ℕ} (v : J.Def k) :
    J.LocallyTrivial v := by
  by_contra h
  obtain ⟨G, hG⟩ := exists_comp_ne_zero (K := ℂ) I.hE triv end_OC hg
  obtain ⟨G', hG'⟩ := J.forms_lift_of_not_locally_trivial v h G
  exact hG (comp_eq_zero_of_extends I.hE G G' hG')

/-- **Theorem 1.2 (iii), conditional on the listed inputs.** If `V` has a deformation over some
`D_k` that is not locally trivial, then the normal sequence of `C` in `Y` splits. -/
theorem DeformationInputs.splits_of_not_locally_trivial (J : DeformationInputs H)
    (Q : CubicInputs I) {k : ℕ} (v : J.Def k) (h : ¬ J.LocallyTrivial v) :
    ∃ r : I.E.X₂ ⟶ I.E.X₁, I.E.f ≫ r = 𝟙 I.E.X₁ := by
  apply exists_retraction I.hE
  by_contra he
  obtain ⟨c, hc⟩ := Q.serre₃ _ he
  apply hc
  have hle : AddSubgroup.closure {c | ∃ F G, Q.prod F G = c} ≤ (Q.pair₃ I.hE.extClass).ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨F, G, rfl⟩
    obtain ⟨G', hG'⟩ := J.forms_lift_of_not_locally_trivial v h G
    change Q.pair₃ I.hE.extClass (Q.prod F G) = 0
    rw [Q.pair_prod, comp_eq_zero_of_extends I.hE G G' hG', Q.pair_zero]
  exact hle (Q.span ▸ AddSubgroup.mem_top c)

/-- **Corollary 1.3, conditional on the listed inputs.** Here `T` is the sequence
`0 → Ω¹_Y(-C) → Ω¹_Y → Ω¹_Y|_C → 0` on `Y`. If `H⁰(Y, Ω¹_Y) = 0` (as for a K3 surface),
`H¹(Y, Ω¹_Y(-C)) = 0` (Serre vanishing for `C ∈ |mH|`, `m` large) and `H⁰(C, K) ≠ 0`, then
every deformation of `V` over every `D_k` is locally trivial. -/
theorem DeformationInputs.locally_trivial_of_K3 (J : DeformationInputs H)
    {𝒴 : Type*} [Category 𝒴] [Abelian 𝒴] [HasExt 𝒴] {T : ShortComplex 𝒴} (hT : T.ShortExact)
    (OY : 𝒴) (h0 : ∀ a : OY ⟶ T.X₂, a = 0) (h1 : ∀ a : Ext OY T.X₁ 1, a = 0)
    (sections : (I.E.X₂ ⟶ I.OC) ≃+ (OY ⟶ T.X₃)) (hg : ∃ G : I.E.X₁ ⟶ I.OC, G ≠ 0)
    {k : ℕ} (v : J.Def k) : J.LocallyTrivial v := by
  by_contra h
  obtain ⟨G, hG⟩ := hg
  obtain ⟨G', rfl⟩ := J.forms_lift_of_not_locally_trivial v h G
  apply hG
  have : G' = 0 := sections.injective (by
    rw [hom_eq_zero_of_ext hT h0 h1 (sections G'), map_zero])
  rw [this, Limits.comp_zero]

end Conclusion

end SchoenSmoothability
