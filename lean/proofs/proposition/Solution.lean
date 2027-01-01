import Target
import Tripod.GrowthStrict

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have h := Tripod.signedGrowth (2*n) (by omega)
  rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, one_mul] at h
  exact sub_pos.mp h
