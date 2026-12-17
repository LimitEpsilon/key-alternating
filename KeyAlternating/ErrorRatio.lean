import KeyAlternating.Radius

/-!
# Long-run comparison of worst-pair errors

At a fixed width the limiting root of the error ratio is the ratio of the
spectral radii. If that ratio is less than one, the relative error tends to zero.
-/

open Filter Topology

namespace KeyAlternating

variable {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V] [Module (ZMod 2) V]
    [AddCommGroup W] [Fintype W] [DecidableEq W] [Module (ZMod 2) W]
    (P : Equiv.Perm V) (Q : Equiv.Perm W)

/-- The limiting root compares the two worst-pair errors at the same step. -/
theorem worst_ratio_root (hq : 0 < rate Q) :
    Tendsto (fun k : ℕ => (worst P k / worst Q k) ^ (1 / (k : ℝ))) atTop
      (𝓝 (rate P / rate Q)) := by
  refine ((worst_root_tendsto P).div (worst_root_tendsto Q) hq.ne').congr' ?_
  refine Eventually.of_forall fun k => ?_
  exact (Real.div_rpow (show 0 ≤ worst P k from NNReal.coe_nonneg _)
    (show 0 ≤ worst Q k from NNReal.coe_nonneg _) _).symm

/-- Any number between the rate ratio and one gives an eventual geometric upper bound. -/
theorem worst_ratio_tendsto (h : rate P < rate Q) :
    Tendsto (fun k => worst P k / worst Q k) atTop (𝓝 0) := by
  have hp : 0 ≤ rate P := ENNReal.toReal_nonneg
  have hq := hp.trans_lt h
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_one hq).mpr h)
  have hb₀ := (div_nonneg hp hq.le).trans hb.le
  have hn (k : ℕ) : 0 ≤ worst P k / worst Q k :=
    div_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb') (Eventually.of_forall hn) ?_
  filter_upwards [(worst_ratio_root P Q hq).eventually (gt_mem_nhds hb),
    eventually_gt_atTop 0] with k hk hk'
  rw [← Real.rpow_natCast, ← Real.rpow_inv_le_iff_of_pos (hn k) hb₀ (by positivity)]
  simpa only [one_div] using hk.le

end KeyAlternating
