import OMAStatements.S_mo_289463
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac

namespace MO289463Disproof

open MeasureTheory Filter Topology OMA.S_mo_289463
open scoped ENNReal BigOperators

private noncomputable def atomMass (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n + 1)

private noncomputable def P : Measure ℕ :=
  Measure.sum (fun n => atomMass n • Measure.dirac n)

private theorem P_probability : IsProbabilityMeasure P := by
  have hsum : HasSum atomMass 1 := ENNReal.summable.hasSum_iff.mpr (by
    simpa only [atomMass, neg_sub_left, ENNReal.zpow_neg, ← Nat.cast_one (R := ℤ),
      ← Nat.cast_add, zpow_natCast, ENNReal.inv_pow]
      using ENNReal.tsum_two_zpow_neg_add_one)
  exact hsum.isProbabilityMeasure_sum_dirac_ennreal

private theorem measure_atom (n : ℕ) : P {n} = atomMass n := by
  rw [P, Measure.sum_apply _ (measurableSet_singleton n)]
  simp [Set.indicator_apply]

private theorem atomMass_ne_zero (n : ℕ) : atomMass n ≠ 0 := by
  unfold atomMass
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))

private theorem atomMass_tendsto : Tendsto atomMass atTop (𝓝 0) := by
  have h : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).comp (tendsto_add_atTop_nat 1)

private theorem ae_nat_pointwise {p : ℕ → Prop} (h : ∀ᵐ n ∂P, p n) (n : ℕ) : p n :=
  ae_iff_of_countable.mp h n (measure_atom n ▸ atomMass_ne_zero n)

private def spike (n k : ℕ) : ℝ := if k = n then 1 else 0

private noncomputable def X (n : ℕ) : ℕ →ₘ[P] ℝ :=
  AEEqFun.mk (spike n) (measurable_of_countable _).aestronglyMeasurable

private noncomputable def Y : ℕ →ₘ[P] ℝ := AEEqFun.const ℕ 0

private theorem X_apply (n k : ℕ) : X n k = spike n k :=
  ae_nat_pointwise (AEEqFun.coeFn_mk (spike n) _) k

private theorem Y_apply (k : ℕ) : Y k = 0 :=
  ae_nat_pointwise (AEEqFun.coeFn_const (α := ℕ) (μ := P) (0 : ℝ)) k

private theorem X_ne_Y (n : ℕ) : X n ≠ Y := by
  intro h
  have hvalue := congrArg (fun f : ℕ →ₘ[P] ℝ => f n) h
  simp [X_apply, Y_apply, spike] at hvalue

private theorem X_tendsto : TendstoInMeasure P (fun n => (X n : ℕ → ℝ)) atTop Y := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds atomMass_tendsto (fun _ => by simp) (fun n => ?_)
  rw [← measure_atom n]
  apply measure_mono
  intro k hk
  by_contra hkn
  have hne : k ≠ n := fun heq => hkn (Set.mem_singleton_iff.mpr heq)
  have hzero : edist (X n k) (Y k) = 0 := by simp [X_apply, Y_apply, spike, hne]
  exact (not_le_of_gt hε) (hzero ▸ hk)

-- Every positive rate bounds these spikes in probability. The threshold only
-- needs to cover the finitely many indices whose atoms still have large mass.
private theorem spike_rate {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) :
    RateDef2 P (fun n => (X n : ℕ → ℝ)) Y r := by
  intro ε hε
  have hε' : 0 < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (atomMass_tendsto.eventually_lt_const hε')
  have hnonneg (m : ℕ) : 0 ≤ (r m)⁻¹ := inv_nonneg.mpr (hr m).le
  let K : ℝ := 1 + ∑ m ∈ Finset.range N, (r m)⁻¹
  have hK : 0 < K := by
    dsimp [K]
    have hsum := Finset.sum_nonneg (s := Finset.range N) (fun m _ => hnonneg m)
    linarith
  refine ⟨K, hK, fun n => ?_⟩
  by_cases hn : n < N
  · have hinv : (r n)⁻¹ < K := by
      have hle := Finset.single_le_sum (fun m _ => hnonneg m) (Finset.mem_range.mpr hn)
      dsimp [K]
      linarith
    have hempty : {k | K < (r n)⁻¹ * |X n k - Y k|} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k
      change ¬ K < (r n)⁻¹ * |X n k - Y k|
      by_cases hkn : k = n
      · simpa [X_apply, Y_apply, spike, hkn] using hinv.le
      · simpa [X_apply, Y_apply, spike, hkn] using hK.le
    rw [hempty, measure_empty]
    exact hε'
  · apply lt_of_le_of_lt _ (hN n (Nat.le_of_not_gt hn))
    rw [← measure_atom n]
    apply measure_mono
    intro k hk
    by_contra hkn
    have hne : k ≠ n := fun heq => hkn (Set.mem_singleton_iff.mpr heq)
    have hk' : K < (r n)⁻¹ * |X n k - Y k| := hk
    exact (not_lt_of_ge hK.le) (by simpa [X_apply, Y_apply, spike, hne] using hk')

private theorem main_false :
    (∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
      ∃ d : MetricSpace (Ω →ₘ[P] ℝ),
        (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ),
          Tendsto (fun n => d.dist (X n) Y) atTop (𝓝 0) ↔
            TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ)) ∧
        (∀ (X : ℕ → (Ω →ₘ[P] ℝ)) (Y : Ω →ₘ[P] ℝ) (r : ℕ → ℝ),
          TendstoInMeasure P (fun n => (X n : Ω → ℝ)) atTop (Y : Ω → ℝ) →
          (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
          (RateDef1 d.dist X Y r ↔ RateDef2 P (fun n => (X n : Ω → ℝ)) (Y : Ω → ℝ) r))) →
      False := by
  intro h
  obtain ⟨d, hconv, hrate⟩ := h ℕ inferInstance P P_probability
  let _ : MetricSpace (ℕ →ₘ[P] ℝ) := d
  let a (n : ℕ) : ℝ := d.dist (X n) Y
  have ha (n : ℕ) : 0 < a n := dist_pos.mpr (X_ne_Y n)
  have ha₀ : Tendsto a atTop (𝓝 0) := (hconv X Y).mpr X_tendsto
  let r (n : ℕ) : ℝ := a n / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := div_pos (ha n) (by positivity)
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ha₀ (fun n => (hr n).le) (fun n => ?_)
    exact div_le_self (ha n).le (by linarith)
  obtain ⟨C, hC⟩ := (hrate X Y r X_tendsto hr hr₀).mpr (spike_rate hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  obtain ⟨m, hm⟩ := exists_nat_gt C
  let n := max N m
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N m
  have hratio : (r n)⁻¹ * a n = (n : ℝ) + 1 := by
    dsimp [r]
    field_simp [(ha n).ne']
  have hbound := hN n (le_max_left N m)
  change (r n)⁻¹ * a n ≤ C at hbound
  rw [hratio] at hbound
  linarith

end MO289463Disproof

/-- The sequence of singleton spikes disproves the metric characterization. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) :=
  MO289463Disproof.main_false
