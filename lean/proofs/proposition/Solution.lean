import Target
import AxesCount

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨a,b,c,_⟩ := Axes.counts
  refine ⟨Axes.lengths,Axes.tight,?_,?_,?_,Axes.longest,?_⟩
  · rw [Axes.cardEq 4 _ (by norm_num)]
    exact a
  · rw [Axes.cardEq 12 _ (by norm_num)]
    exact b
  · rw [Axes.cardEq 20 _ (by norm_num)]
    exact c
  · simp [lengthSum,Axes.lengths,div_eq_mul_inv]
