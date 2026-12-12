import Target
import Merca.Row

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hrow := h 58 1 (by decide) (by decide)
  rw [Merca.counterexample] at hrow
  norm_num at hrow
