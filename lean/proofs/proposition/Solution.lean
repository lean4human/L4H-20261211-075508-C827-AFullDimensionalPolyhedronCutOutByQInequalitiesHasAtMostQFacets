import Target

/-! Each relative facet of `T = {x | ∀ i, 0 ≤ φ i x}` equals `T ∩ {φ i = 0}` for some
index `i` whose linear part is nonzero; hence there are at most `q` facets. -/

/-- Affine forms expand around a base point. -/
theorem wp_aff_expand {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) (x y : E) :
    g x = g y + g.linear (x - y) := by
  have h := g.linear_apply_vsub x y
  simp only [vsub_eq_sub] at h
  rw [h]
  ring

/-- Affine forms along a line. -/
theorem wp_aff_line {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) (c v : E)
    (t : ℝ) : g (c + t • v) = g c + t * g.linear v := by
  rw [wp_aff_expand g (c + t • v) c]
  simp

/-- Affine forms at the midpoint. -/
theorem wp_mid {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ) (c p : E) :
    g (AffineMap.lineMap c p (1 / 2 : ℝ)) = (g c + g p) / 2 := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  ring

/-- An affine form that is degree-zero on `F` has linear part vanishing on `vectorSpan F`. -/
theorem wp_vectorSpan_le_ker {E : Type} [AddCommGroup E] [Module ℝ E] (g : E →ᵃ[ℝ] ℝ)
    (F : Set E) (c : ℝ) (hg : ∀ x ∈ F, g x = c) :
    vectorSpan ℝ F ≤ LinearMap.ker g.linear := by
  rw [vectorSpan_def, Submodule.span_le]
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_vsub.1 hv
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rw [g.linear_apply_vsub, hg x hx, hg y hy, vsub_self]

/-- Every relative facet is cut out by one of the defining forms. -/
theorem wp_facet_eq {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (q : ℕ) (φ : Fin q → E →ᵃ[ℝ] ℝ) (T : Set E) (hT : ∀ x, x ∈ T ↔ ∀ i, 0 ≤ φ i x)
    (hspan : affineSpan ℝ T = ⊤) (F : Set E) (hF : IsRelFacet T F) :
    ∃ i, F = T ∩ {x | φ i x = 0} := by
  obtain ⟨hFne, ψ, hψ, rfl, hdim⟩ := hF
  have hTspan : vectorSpan ℝ T = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  rw [hTspan, finrank_top] at hdim
  have key : ∃ i, (φ i).linear ≠ 0 ∧ ∀ x ∈ T ∩ {x | ψ x = 0}, φ i x = 0 := by
    by_contra hcon
    have hcon' : ∀ i, (φ i).linear ≠ 0 → ∃ x ∈ T ∩ {x | ψ x = 0}, φ i x ≠ 0 := by
      intro i hi
      by_contra h
      apply hcon
      refine ⟨i, hi, fun x hx => ?_⟩
      by_contra hx'
      exact h ⟨x, hx, hx'⟩
    have hc : ∀ s : Finset (Fin q), ∃ c ∈ T ∩ {x | ψ x = 0},
        ∀ i ∈ s, (φ i).linear ≠ 0 → 0 < φ i c := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨c, hc⟩ := hFne
        exact ⟨c, hc, by simp⟩
      | insert j s hj ih =>
        obtain ⟨c, hcF, hcpos⟩ := ih
        by_cases hlin : (φ j).linear = 0
        · refine ⟨c, hcF, ?_⟩
          intro i hi hli
          rcases Finset.mem_insert.1 hi with h | h
          · rw [h] at hli
            exact absurd hlin hli
          · exact hcpos i h hli
        · obtain ⟨p, hpF, hpj⟩ := hcon' j hlin
          have hc0 : ψ c = 0 := hcF.2
          have hp0 : ψ p = 0 := hpF.2
          refine ⟨AffineMap.lineMap c p (1 / 2 : ℝ), ⟨(hT _).2 fun i => ?_, ?_⟩, ?_⟩
          · rw [wp_mid]
            have h1 := (hT c).1 hcF.1 i
            have h2 := (hT p).1 hpF.1 i
            linarith
          · show ψ (AffineMap.lineMap c p (1 / 2 : ℝ)) = 0
            rw [wp_mid, hc0, hp0]
            norm_num
          · intro i hi hli
            rw [wp_mid]
            have h1 := (hT c).1 hcF.1 i
            have h2 := (hT p).1 hpF.1 i
            rcases Finset.mem_insert.1 hi with h | h
            · rw [h] at h1 h2 ⊢
              have h3 : 0 < φ j p := lt_of_le_of_ne h2 (Ne.symm hpj)
              linarith
            · have h3 := hcpos i h hli
              linarith
    obtain ⟨c, hcF, hcpos⟩ := hc Finset.univ
    have hcT := (hT c).1 hcF.1
    have hc0 : ψ c = 0 := hcF.2
    have hlin0 : ∀ v, ψ.linear v = 0 := by
      intro v
      have hev : ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 ≤ φ i (c + t • v) := by
        rw [Filter.eventually_all]
        intro i
        by_cases hli : (φ i).linear = 0
        · refine Filter.Eventually.of_forall fun t => ?_
          rw [wp_aff_line, hli]
          simpa using hcT i
        · have hpos := hcpos i (Finset.mem_univ i) hli
          have hcont : Continuous fun t : ℝ => φ i c + t * (φ i).linear v :=
            continuous_const.add (continuous_id.mul continuous_const)
          have ht := hcont.tendsto 0
          simp only [zero_mul, add_zero] at ht
          filter_upwards [ht.eventually (lt_mem_nhds hpos)] with t htt
          rw [wp_aff_line]
          exact htt.le
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      have hε2 : 0 < ε / 2 := half_pos hε
      have h1 := hball (show dist (ε / 2) (0 : ℝ) < ε by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε2]
        linarith)
      have h2 := hball (show dist (-(ε / 2)) (0 : ℝ) < ε by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε2]
        linarith)
      have e1 : 0 ≤ ψ (c + (ε / 2) • v) := hψ _ ((hT _).2 h1)
      have e2 : 0 ≤ ψ (c + (-(ε / 2)) • v) := hψ _ ((hT _).2 h2)
      rw [wp_aff_line, hc0] at e1 e2
      have hprod : ε / 2 * ψ.linear v = 0 := by
        rw [neg_mul] at e2
        linarith
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · exact h
    have hFT : T ∩ {x | ψ x = 0} = T := by
      apply Set.inter_eq_left.2
      intro x _
      show ψ x = 0
      rw [wp_aff_expand ψ x c, hc0, hlin0]
      ring
    rw [hFT, hTspan, finrank_top] at hdim
    omega
  obtain ⟨i, hli, hvan⟩ := key
  refine ⟨i, ?_⟩
  obtain ⟨f, hfF⟩ := hFne
  have hk : Module.finrank ℝ (LinearMap.ker (φ i).linear) + 1 = Module.finrank ℝ E :=
    Module.Dual.finrank_ker_add_one_of_ne_zero hli
  have hker : vectorSpan ℝ (T ∩ {x | ψ x = 0}) = LinearMap.ker (φ i).linear := by
    apply Submodule.eq_of_le_of_finrank_eq (wp_vectorSpan_le_ker (φ i) _ 0 hvan)
    omega
  have hψker : vectorSpan ℝ (T ∩ {x | ψ x = 0}) ≤ LinearMap.ker ψ.linear :=
    wp_vectorSpan_le_ker ψ _ 0 (fun x hx => hx.2)
  ext y
  constructor
  · intro hy
    exact ⟨hy.1, hvan y hy⟩
  · rintro ⟨hyT, hyi⟩
    refine ⟨hyT, ?_⟩
    show ψ y = 0
    have hf0 : φ i f = 0 := hvan f hfF
    have hy0 : φ i y = 0 := hyi
    have hmem : y - f ∈ LinearMap.ker (φ i).linear := by
      rw [LinearMap.mem_ker]
      have := wp_aff_expand (φ i) y f
      linarith
    rw [← hker] at hmem
    have h2 := hψker hmem
    rw [LinearMap.mem_ker] at h2
    have hψf : ψ f = 0 := hfF.2
    rw [wp_aff_expand ψ y f, hψf, h2]
    ring

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro E _ _ _ q φ hspan
  have hsub : {F : Set E | IsRelFacet {x : E | ∀ i, 0 ≤ φ i x} F} ⊆
      Set.range (fun i => {x : E | ∀ i, 0 ≤ φ i x} ∩ {x | φ i x = 0}) := by
    intro F hF
    obtain ⟨i, hi⟩ := wp_facet_eq q φ {x : E | ∀ i, 0 ≤ φ i x} (fun x => Iff.rfl) hspan F hF
    exact ⟨i, hi.symm⟩
  calc _ ≤ (Set.range (fun i => {x : E | ∀ i, 0 ≤ φ i x} ∩ {x | φ i x = 0})).encard :=
        Set.encard_le_encard hsub
    _ ≤ (Set.univ : Set (Fin q)).encard := by
        rw [← Set.image_univ]
        exact Set.encard_image_le _ _
    _ = (q : ℕ∞) := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
