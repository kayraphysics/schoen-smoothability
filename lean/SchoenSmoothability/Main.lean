import SchoenSmoothability.Homological
import SchoenSmoothability.Local

/-!
# The deduction of Theorem 1.1 (a) from explicitly listed geometric inputs

**Read this first.** Mathlib does not contain the deformation theory of complex spaces,
Serre duality on curves, or the residue sequence of a divisor on a surface. The facts of
that kind which the paper uses are *hypotheses* here. They are the fields of the two
structures `SurfaceInputs` and `DeformationInputs`. Lean checks that Theorem 1.1 (a) follows
from them. Lean does not check the fields themselves, and it does not check that the surface
`V = A ∪ (C × C)` satisfies them. That is done in the paper.

So `locally_trivial` below is a conditional theorem, not a full formalization.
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
  /-- the sequence `0 → T_C → T_A|_C → N_{C/A} → 0` -/
  E : ShortComplex 𝒞
  hE : E.ShortExact
  /-- `T_A` is trivial of rank two -/
  triv : E.X₂ ≅ OC ⊞ OC
  /-- `H⁰(C, O_C) = ℂ` -/
  end_OC : Module.finrank ℂ (OC ⟶ OC) = 1
  /-- the genus of `C`, with `Hom(T_C, O_C) = H⁰(C, K)` of dimension `g` -/
  g : ℕ
  genus : Module.finrank ℂ (E.X₁ ⟶ OC) = g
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
  /-- the residue computation: `ψ_* ι τ(e) = c (e · F · G)` with `c ≠ 0` -/
  residue : ∀ F G, pair (hE.extClass.comp (Ext.mk₀ G) (add_zero 1)) F ≠ 0 →
    polar.comp (Ext.mk₀ (psi F G).τ₃) (add_zero 1) ≠ 0

section Surface

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞] [HasExt.{w} 𝒞]
  {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]

/-- **Corollary 6.2.** For `g ≥ 3` there are `F` and `G` with `tr (e · F · G) ≠ 0`. -/
theorem SurfaceInputs.exists_pair_ne_zero (I : SurfaceInputs 𝒞 𝒮) (hg : 3 ≤ I.g) :
    ∃ F G, I.pair (I.hE.extClass.comp (Ext.mk₀ G) (add_zero 1)) F ≠ 0 := by
  obtain ⟨G, hG⟩ := exists_comp_ne_zero (K := ℂ) I.hE I.triv I.end_OC (by rw [I.genus]; exact hg)
  obtain ⟨F, hF⟩ := I.serre _ hG
  exact ⟨F, G, hF⟩

/-- **Proposition 6.3.** For `g ≥ 3` the image of the polar class under the connecting map
`H¹(Δ, T_S(Δ)|_Δ) → H²(S, T_S)` is not zero. -/
theorem SurfaceInputs.connecting_polar_ne_zero (I : SurfaceInputs 𝒞 𝒮) (hg : 3 ≤ I.g) :
    I.polar.comp I.hP.extClass (by norm_num : 1 + 1 = 2) ≠ 0 := by
  obtain ⟨F, G, hFG⟩ := I.exists_pair_ne_zero hg
  exact connecting_ne_zero_of_map ℂ I.hP I.hW (I.psi F G) I.polar I.h1 I.h2 I.vanish
    (I.residue F G hFG)

end Surface

/-- Inputs about the deformations of `V` over `D_k = Spec ℂ[t]/(t^(k+1))`. -/
structure DeformationInputs {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞]
    [HasExt.{w} 𝒞] {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
    (I : SurfaceInputs 𝒞 𝒮) where
  /-- flat deformations of `V` over `D_k` -/
  Def : ℕ → Type
  /-- restriction from `D_{k+1}` to `D_k` -/
  restrict : ∀ {k}, Def (k + 1) → Def k
  /-- local triviality -/
  LocallyTrivial : ∀ {k}, Def k → Prop
  /-- over the point `D_0` there is nothing to deform -/
  zero : ∀ v : Def 0, LocallyTrivial v
  /-- the class `τ(𝒱) ∈ H⁰(C, N_{C/A} ⊗ N_{Δ/S}) = ℂ` of Proposition 3.1 -/
  tau : ∀ {k}, Def (k + 1) → ℂ
  /-- Proposition 3.1 (iii) -/
  trivial_of_tau : ∀ {k} (v : Def (k + 1)), LocallyTrivial (restrict v) → tau v = 0 →
    LocallyTrivial v
  /-- Proposition 5.1: if `τ(𝒱) ≠ 0`, then the polar class lifts to `H¹(S, T_S(Δ))` -/
  lift_of_tau : ∀ {k} (v : Def (k + 1)), LocallyTrivial (restrict v) → tau v ≠ 0 →
    ∃ y : Ext I.OS I.P.X₂ 1, y.comp (Ext.mk₀ I.P.g) (add_zero 1) = I.polar

section Conclusion

variable {𝒞 : Type u} [Category.{v} 𝒞] [Abelian 𝒞] [Linear ℂ 𝒞] [HasExt.{w} 𝒞]
  {𝒮 : Type u'} [Category.{v'} 𝒮] [Abelian 𝒮] [Linear ℂ 𝒮] [HasExt.{w'} 𝒮]
  {I : SurfaceInputs 𝒞 𝒮}

/-- For `g ≥ 3` no deformation starts to smooth the double curve, at any order. -/
theorem DeformationInputs.tau_eq_zero (J : DeformationInputs I) (hg : 3 ≤ I.g) {k : ℕ}
    (v : J.Def (k + 1)) (hv : J.LocallyTrivial (J.restrict v)) : J.tau v = 0 := by
  by_contra h
  exact I.connecting_polar_ne_zero hg
    (connecting_eq_zero_of_lift I.hP I.polar (J.lift_of_tau v hv h))

/-- **Theorem 1.1 (a), conditional on the listed inputs.** For `g ≥ 3` and every `k`, every
deformation of `V` over `D_k` is locally trivial. -/
theorem DeformationInputs.locally_trivial (J : DeformationInputs I) (hg : 3 ≤ I.g) :
    ∀ {k : ℕ} (v : J.Def k), J.LocallyTrivial v
  | 0, v => J.zero v
  | _ + 1, v =>
    have hv := J.locally_trivial hg (J.restrict v)
    J.trivial_of_tau v hv (J.tau_eq_zero hg v hv)

end Conclusion

end SchoenSmoothability
