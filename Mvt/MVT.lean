/-
Copyright (c) 2026 Alfie Band. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alfie Band
-/

import Mathlib

/-!
This file proves the Mean Value Theorem (MVT) using the EVT and Rolle's Theorem.
The EVT is proven from the Bolzano-Weierstrass theorem, which acts as an entry to the proof chain.
-/

-- starting lemma used for the EVT, use BW to show the image of f is bounded
theorem bounded_image {f : ℝ → ℝ} {a b : ℝ} (h_cont : ContinuousOn f (Set.Icc a b))
: BddAbove (f '' Set.Icc a b) := by
  by_contra h
  rw[not_bddAbove_iff] at h
  -- translate bounds into a sequence of points for BW
  have hstep : ∀ n : ℕ, ∃ x ∈ Set.Icc a b, (n : ℝ) < f x := by
    intro n
    obtain ⟨y, ⟨x, hx, rfl⟩, hny⟩ := h n
    exact ⟨x, hx, hny⟩
  choose xs hxs_mem hxs_bound using hstep
  -- application of BW
  have hbdd : Bornology.IsBounded (Set.Icc a b) := isCompact_Icc.isBounded
  obtain ⟨c, hc_closure, φ, hφ_mono, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded hbdd hxs_mem
  have hc_mem : c ∈ Set.Icc a b := by
    rwa [isClosed_Icc.closure_eq] at hc_closure
  -- sequence converges within the interval, so f(xs(φ(n))) converges to f(c)
  have hwithin : Filter.Tendsto (xs ∘ φ) Filter.atTop (nhdsWithin c (Set.Icc a b)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hφ_tendsto, Filter.Eventually.of_forall fun n => hxs_mem (φ n)⟩
  have hf_tendsto : Filter.Tendsto (fun n => f (xs (φ n))) Filter.atTop (nhds (f c)) :=
    Filter.Tendsto.comp (h_cont c hc_mem) hwithin
  -- but f(xs(φ(n))) diverges by construction
  have hf_toInf : Filter.Tendsto (fun n => f (xs (φ n))) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun n => (hxs_bound (φ n)).le)
    exact tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  -- contradiction
  have h1 : ∀ᶠ n in Filter.atTop, f (xs (φ n)) < f c + 1 :=
    (tendsto_order.mp hf_tendsto).2 (f c + 1) (by linarith)
  have h2 : ∀ᶠ n in Filter.atTop, f c + 1 ≤ f (xs (φ n)) :=
    hf_toInf.eventually_ge_atTop (f c + 1)
  obtain ⟨n, hn1, hn2⟩ := (h1.and h2).exists
  linarith

theorem EVT_max {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h_cont : ContinuousOn f (Set.Icc a b))
: ∃ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f x ≤ f c := by
  -- attain a supremum of f using previously proven boundedness
  have hbdd : BddAbove (f '' Set.Icc a b) := bounded_image h_cont
  have hne : (f '' Set.Icc a b).Nonempty := (Set.nonempty_Icc.mpr hab).image f
  set M := sSup (f '' Set.Icc a b) with hM_def
  -- construct a sequence of points approaching the supremum
  have hstep : ∀ n : ℕ, ∃ x ∈ Set.Icc a b, M - 1/(n+1) < f x ∧ f x ≤ M := by
    intro n
    have hlt : M - 1/((n:ℝ)+1) < M := by
      have h1n : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
      linarith
    obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_lt_csSup hne hlt
    obtain ⟨x, hx, rfl⟩ := hy_mem
    exact ⟨x, hx, hy_lt, le_csSup hbdd ⟨x, hx, rfl⟩⟩
  choose xs hxs_mem hxs_lb hxs_ub using hstep
  -- show that the sequence converges to the supremum
  have hsqueeze : Filter.Tendsto (fun n => f (xs n)) Filter.atTop (nhds M) := by
    have h_inv : Filter.Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) Filter.atTop (nhds 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat  -- verify with exact?
    have h_lb : Filter.Tendsto (fun n : ℕ => M - 1/((n:ℝ)+1)) Filter.atTop (nhds M) := by
      simpa using h_inv.const_sub M
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lb tendsto_const_nhds
      (fun n => (hxs_lb n).le) hxs_ub
  -- use BW to extract a convergent subsequence of xs
  have hbdd_set : Bornology.IsBounded (Set.Icc a b) := isCompact_Icc.isBounded
  obtain ⟨c, hc_closure, φ, hφ_mono, hφ_tendsto⟩ :=
    tendsto_subseq_of_bounded hbdd_set hxs_mem
  have hc_mem : c ∈ Set.Icc a b := by rwa [isClosed_Icc.closure_eq] at hc_closure
  -- sequence converges within the interval through continuity
  have hwithin : Filter.Tendsto (xs ∘ φ) Filter.atTop (nhdsWithin c (Set.Icc a b)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tendsto, Filter.Eventually.of_forall fun n => hxs_mem (φ n)⟩
  have hc_within : Filter.Tendsto f (nhdsWithin c (Set.Icc a b)) (nhds (f c)) := h_cont c hc_mem
  have hf_tendsto : Filter.Tendsto (fun n => f (xs (φ n))) Filter.atTop (nhds (f c)) :=
    Filter.Tendsto.comp hc_within hwithin
  -- this a subsequence of the original sequence, so it also converges to M
  have hsqueeze_sub : Filter.Tendsto (fun n => f (xs (φ n))) Filter.atTop (nhds M) :=
    hsqueeze.comp hφ_mono.tendsto_atTop
  -- by uniqueness of limits, f(c) = M
  have hfc_eq_M : f c = M := tendsto_nhds_unique hf_tendsto hsqueeze_sub
  refine ⟨c, hc_mem, ?_⟩
  intro x hx
  rw [hfc_eq_M]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

theorem EVT_min {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∃ d ∈ Set.Icc a b, ∀ x ∈ Set.Icc a b, f d ≤ f x := by
  -- apply the maximising version to -f to attain the minimum of f
  have hf_neg : ContinuousOn (fun x => -f x) (Set.Icc a b) := hf.neg
  obtain ⟨d, hd_mem, hd_max⟩ := EVT_max hab hf_neg
  refine ⟨d, hd_mem, fun x hx => ?_⟩
  have := hd_max x hx
  linarith

theorem Rolle {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h_cont : ContinuousOn f (Set.Icc a b))
(h_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (h_eq : f a = f b)
: ∃ c ∈ Set.Ioo a b, deriv f c = 0 := by
  -- obtain both extrema on [a,b] from EVT
  obtain ⟨c, hc_mem, hc_max⟩ := EVT_max hab.le h_cont
  obtain ⟨d, hd_mem, hd_min⟩ := EVT_min hab.le h_cont
  -- double cases split on whether the max and min are equal to f(a) and f(b)
  by_cases hc : f c = f a
  · by_cases hd : f d = f a
    · -- f is constant
      have h_const : ∀ x ∈ Set.Icc a b, f x = f a := by
        -- squeeze and use that f(c) = f(d)
        intro x hx
        have h_le : f d ≤ f x := hd_min x hx
        have h_ge : f x ≤ f c := hc_max x hx
        linarith [h_le, h_ge, hc, hd]
      have h_deriv : ∀ x ∈ Set.Ioo a b, deriv f x = 0 := by
        intro x hx
        have hs_nhds : Set.Icc a b ∈ nhds x := Icc_mem_nhds hx.1 hx.2
        have heq : f =ᶠ[nhds x] (fun _ => f a) :=
          -- f = f(a) in some neighborhood of x
          Filter.eventually_of_mem hs_nhds h_const
        rw [heq.deriv_eq]
        exact deriv_const x (f a)
      -- use the midpoint as a convenient witness
      set m := (a+b)/2 with hm_def
      have m_mem : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      exact ⟨m, m_mem, h_deriv m m_mem⟩
    · -- min is in interior
      -- show that d must be in the interior
      have hd_ne_a : d ≠ a := fun h => hd (h ▸ rfl)
      have hd_ne_b : d ≠ b := fun h => hd (h ▸ h_eq.symm)
      have hd_int : d ∈ Set.Ioo a b :=
        ⟨hd_mem.1.lt_of_ne (Ne.symm hd_ne_a), hd_mem.2.lt_of_ne hd_ne_b⟩
      refine ⟨d, hd_int, ?_⟩
      -- show that the derivative is zero at d by translating 'global min' to 'local min'
      -- and using the local min lemma
      have hd_at : DifferentiableAt ℝ f d :=
        h_diff.differentiableAt (isOpen_Ioo.mem_nhds hd_int)
      have hs_nhds : Set.Icc a b ∈ nhds d := Icc_mem_nhds hd_int.1 hd_int.2
      have hd_min' : IsMinOn f (Set.Icc a b) d := hd_min
      exact (hd_min'.isLocalMin hs_nhds).hasDerivAt_eq_zero hd_at.hasDerivAt
  · -- max is in interior (mirror logic of the min case)
    have hc_ne_a : c ≠ a := fun h => hc (h ▸ rfl)
    have hc_ne_b : c ≠ b := fun h => hc (h ▸ h_eq.symm)
    have hc_int : c ∈ Set.Ioo a b :=
      ⟨hc_mem.1.lt_of_ne (Ne.symm hc_ne_a), hc_mem.2.lt_of_ne hc_ne_b⟩
    refine ⟨c, hc_int, ?_⟩
    have hd_at : DifferentiableAt ℝ f c :=
      h_diff.differentiableAt (isOpen_Ioo.mem_nhds hc_int)
    have hs_nhds : Set.Icc a b ∈ nhds c := Icc_mem_nhds hc_int.1 hc_int.2
    have hc_max' : IsMaxOn f (Set.Icc a b) c := hc_max
    exact (hc_max'.isLocalMax hs_nhds).hasDerivAt_eq_zero hd_at.hasDerivAt

theorem MVT {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (h_cont : ContinuousOn f (Set.Icc a b))
(h_diff : DifferentiableOn ℝ f (Set.Ioo a b))
: ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  -- create auxiliary function to apply Rolle's theorem
  set γ := fun x => ((f b - f a) / (b - a)) * (x - a) + f a with γ_def
  set g := fun x => f x - γ x with g_def
  rw [γ_def] at g_def
  -- show that g is continuous on [a,b]
  have h_cont_g : ContinuousOn g (Set.Icc a b) := by
    rw [g_def]
    fun_prop
  -- show that g is differentiable on (a,b)
  have h_diff_g : DifferentiableOn ℝ g (Set.Ioo a b) := by
    rw [g_def]
    fun_prop
  -- show that g(a) = g(b) = 0
  have hg_eq : g a = g b := by
    rw [g_def]
    grind
  -- apply Rolle's theorem to g to obtain the desired c
  obtain ⟨c, hc_mem, hc_deriv⟩ := Rolle hab h_cont_g h_diff_g hg_eq
  refine ⟨c, hc_mem, ?_⟩
  -- f is differentiable at c
  have hf_deriv : HasDerivAt f (deriv f c) c :=
    (h_diff.differentiableAt (isOpen_Ioo.mem_nhds hc_mem)).hasDerivAt
  -- g is differentiable at c
  have hγ_deriv : HasDerivAt γ ((f b - f a) / (b - a)) c := by
    rw [γ_def]
    have h1 : HasDerivAt (fun x : ℝ => x - a) 1 c := (hasDerivAt_id c).sub_const a
    have h2 : HasDerivAt (fun x : ℝ => (f b - f a) / (b - a) * (x - a))
        ((f b - f a) / (b - a) * 1) c := h1.const_mul _
    simpa using h2.add_const (f a)
  have hg_deriv : HasDerivAt g (deriv f c - (f b - f a) / (b - a)) c :=
    hf_deriv.sub hγ_deriv
  -- solve for g'(c)
  have heq : deriv g c = deriv f c - (f b - f a) / (b - a) := hg_deriv.deriv
  rw [hc_deriv] at heq
  linarith

-- a standard corollary of the MVT is that if the derivative is zero, then the function is constant
-- assume wlog that p < q
theorem zero_deriv_eq_const {f : ℝ → ℝ} {a b : ℝ} (h_cont : ContinuousOn f (Set.Icc a b))
(h_diff : DifferentiableOn ℝ f (Set.Ioo a b)) (h_deriv : ∀ x ∈ Set.Ioo a b, deriv f x = 0)
: ∀ p ∈ Set.Ioo a b, ∀ q ∈ Set.Ioo a b, p < q → f p = f q := by
  intro p hp q hq hpq
  -- obtain MVT assumptions for the interval [p,q] ⊆ [a,b]
  have h_cont' : ContinuousOn f (Set.Icc p q) := h_cont.mono (Set.Icc_subset_Icc hp.1.le hq.2.le)
  have h_diff' : DifferentiableOn ℝ f (Set.Ioo p q) :=
    h_diff.mono (Set.Ioo_subset_Ioo hp.1.le hq.2.le)
  -- apply MVT
  obtain ⟨c, hc_mem_pq, hc_deriv⟩ := MVT hpq h_cont' h_diff'
  -- since c is in (p,q), it is also in (a,b)
  have hc_mem_ab : c ∈ Set.Ioo a b :=
    ⟨by linarith [hp.1, hp.2, hq.1, hq.2, hc_mem_pq.1, hc_mem_pq.2],
    by linarith [hp.1, hp.2, hq.1, hq.2, hc_mem_pq.1, hc_mem_pq.2]⟩
  -- apply derivative assumption and simplify
  have h1 : deriv f c = 0 := h_deriv c hc_mem_ab
  rw [hc_deriv] at h1
  have hpq : q - p ≠ 0 := sub_ne_zero_of_ne hpq.ne.symm
  field_simp at h1
  linarith
