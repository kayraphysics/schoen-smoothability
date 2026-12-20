import Mathlib

/-!
# The homological part of the obstruction argument

Sheaf cohomology `H^i(X, F)` is `Ext^i(O_X, F)`, so the long exact sequences used in the
paper are the long exact sequences of `Ext` in an abelian category. Everything in this file
is proved unconditionally, for an arbitrary abelian category.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace SchoenSmoothability

universe w v u

section Extension

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **Lemma 6.1.** Let `0 → T → M → N → 0` be exact with class `e`, and let `G : T ⟶ Y`.
If `G · e = 0` in `Ext¹(N, Y)`, then `G` extends to `M`. -/
theorem extends_of_comp_eq_zero {E : ShortComplex C} (hE : E.ShortExact) {Y : C}
    (G : E.X₁ ⟶ Y) (h : hE.extClass.comp (Ext.mk₀ G) (add_zero 1) = 0) :
    ∃ G' : E.X₂ ⟶ Y, E.f ≫ G' = G := by
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hE Y (Ext.mk₀ G) (add_zero 1) h
  obtain ⟨G', rfl⟩ := (Ext.mk₀_bijective E.X₂ Y).2 x₂
  refine ⟨G', (Ext.mk₀_bijective E.X₁ Y).1 ?_⟩
  simpa using hx₂

/-- The converse of `extends_of_comp_eq_zero`. -/
theorem comp_eq_zero_of_extends {E : ShortComplex C} (hE : E.ShortExact) {Y : C}
    (G : E.X₁ ⟶ Y) (G' : E.X₂ ⟶ Y) (h : E.f ≫ G' = G) :
    hE.extClass.comp (Ext.mk₀ G) (add_zero 1) = 0 := by
  rw [← h, ← Ext.mk₀_comp_mk₀, hE.extClass_comp_assoc]

/-- If the class of an extension is zero, the extension splits. -/
theorem exists_retraction {E : ShortComplex C} (hE : E.ShortExact) (h : hE.extClass = 0) :
    ∃ r : E.X₂ ⟶ E.X₁, E.f ≫ r = 𝟙 E.X₁ :=
  extends_of_comp_eq_zero hE (𝟙 E.X₁) (by rw [h, Ext.zero_comp])

/-- The step in the proof of Corollary 1.3: if `Hom(O, M) = 0` and `Ext¹(O, M') = 0`, then
`Hom(O, M'') = 0` for a short exact sequence `0 → M' → M → M'' → 0`. -/
theorem hom_eq_zero_of_ext {S : ShortComplex C} (hS : S.ShortExact) {O : C}
    (h0 : ∀ a : O ⟶ S.X₂, a = 0) (h1 : ∀ a : Ext O S.X₁ 1, a = 0) (s : O ⟶ S.X₃) : s = 0 := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ O hS (Ext.mk₀ s) (zero_add 1) (h1 _)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective O S.X₂).2 x
  apply (Ext.mk₀_bijective O S.X₃).1
  rw [← hx, h0 a]
  simp

/-- **The dimension count in the proof of Theorem 1.1.** Suppose the middle term is `O ⊞ O`
(for the paper: the tangent bundle of an abelian surface is trivial), `End O` is
one-dimensional (`H⁰(C, O_C) = ℂ`), and `Hom(T, O)` has dimension at least `3`
(`h⁰(C, K) = g ≥ 3`). Then some `G : T ⟶ O` satisfies `G · e ≠ 0`. -/
theorem exists_comp_ne_zero {K : Type*} [Field K] [Linear K C]
    {E : ShortComplex C} (hE : E.ShortExact) {O : C} (triv : E.X₂ ≅ O ⊞ O)
    (hO : Module.finrank K (O ⟶ O) = 1) (hg : 3 ≤ Module.finrank K (E.X₁ ⟶ O)) :
    ∃ G : E.X₁ ⟶ O, hE.extClass.comp (Ext.mk₀ G) (add_zero 1) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : Module.Finite K (O ⟶ O) := Module.finite_of_finrank_pos (by omega)
  let Φ : ((O ⟶ O) × (O ⟶ O)) →ₗ[K] (E.X₁ ⟶ O) :=
    { toFun := fun p => E.f ≫ triv.hom ≫ biprod.desc p.1 p.2
      map_add' := by
        intro p q
        have : biprod.desc (p + q).1 (p + q).2
            = biprod.desc p.1 p.2 + biprod.desc q.1 q.2 := by
          ext <;> simp
        rw [this]; simp
      map_smul' := by
        intro c p
        have : biprod.desc (c • p).1 (c • p).2 = c • biprod.desc p.1 p.2 := by
          ext <;> simp
        rw [this]; simp }
  have hΦ : Function.Surjective Φ := by
    intro G
    obtain ⟨G', hG'⟩ := extends_of_comp_eq_zero hE G (hcon G)
    refine ⟨(biprod.inl ≫ triv.inv ≫ G', biprod.inr ≫ triv.inv ≫ G'), ?_⟩
    have : biprod.desc (biprod.inl ≫ triv.inv ≫ G') (biprod.inr ≫ triv.inv ≫ G')
        = triv.inv ≫ G' := by
      ext <;> simp
    change E.f ≫ triv.hom ≫ biprod.desc _ _ = G
    rw [this]; simpa using hG'
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := Φ) hΦ
  rw [Module.finrank_prod, hO] at h1
  omega

/-- The connecting map kills classes that lift to the middle term. -/
theorem connecting_eq_zero_of_lift {S : ShortComplex C} (hS : S.ShortExact) {U : C}
    (x : Ext U S.X₃ 1) (h : ∃ y : Ext U S.X₂ 1, y.comp (Ext.mk₀ S.g) (add_zero 1) = x) :
    x.comp hS.extClass (by norm_num : 1 + 1 = 2) = 0 := by
  obtain ⟨y, rfl⟩ := h
  rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]

/-- **Proposition 6.2, the homological step.** Let `φ : S ⟶ S'` be a map of short exact
sequences and `x ∈ Ext¹(U, S.X₃)`. Suppose `Ext¹(U, S'.X₃)` and `Ext²(U, S'.X₁)` are
one-dimensional and `Ext²(U, S'.X₂) = 0`. If the image of `x` in `Ext¹(U, S'.X₃)` is not
zero, then the image of `x` under the connecting map of `S` is not zero. -/
theorem connecting_ne_zero_of_map (K : Type*) [Field K] [Linear K C]
    {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') {U : C}
    (x : Ext U S.X₃ 1)
    (h1 : Module.finrank K (Ext U S'.X₃ 1) = 1) (h2 : Module.finrank K (Ext U S'.X₁ 2) = 1)
    (vanish : ∀ a : Ext U S'.X₂ 2, a = 0)
    (hx : x.comp (Ext.mk₀ φ.τ₃) (add_zero 1) ≠ 0) :
    x.comp hS.extClass (by norm_num : 1 + 1 = 2) ≠ 0 := by
  intro h0
  have : Module.Finite K (Ext U S'.X₃ 1) := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite K (Ext U S'.X₁ 2) := Module.finite_of_finrank_pos (by omega)
  -- the connecting map of `S'`, as a linear map between one-dimensional spaces
  let δ : Ext U S'.X₃ 1 →ₗ[K] Ext U S'.X₁ 2 :=
    { toFun := fun y => y.comp hS'.extClass (by norm_num : 1 + 1 = 2)
      map_add' := fun y z => Ext.add_comp _ _ _ _
      map_smul' := fun c y => Ext.smul_comp _ _ _ _ }
  have hsurj : Function.Surjective δ := fun a =>
    Ext.covariant_sequence_exact₁ U hS' a (vanish _) (by norm_num : 1 + 1 = 2)
  have hinj : Function.Injective δ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [h1, h2])).2 hsurj
  apply hx
  apply hinj
  rw [map_zero]
  change (x.comp (Ext.mk₀ φ.τ₃) (add_zero 1)).comp hS'.extClass (by norm_num : 1 + 1 = 2) = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ← hS.extClass_naturality hS' φ,
    ← Ext.comp_assoc_of_third_deg_zero, h0, Ext.zero_comp]

end Extension

end SchoenSmoothability
