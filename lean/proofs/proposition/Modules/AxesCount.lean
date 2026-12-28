import Target

namespace Axes
def a (i : Fin 6) : Fin 3 → ℤ :=
  ![![1,1,0],![1,-1,0],![1,0,1],![1,0,-1],![0,1,1],![0,1,-1]] i
def z (e : Fin 6 → Bool) (k : Fin 3) : ℤ :=
  ∑ i, (if e i then 1 else -1) * a i k
def score (e : Fin 6 → Bool) : ℤ := ∑ k, z e k * z e k

theorem scale (i : Fin 6) (k : Fin 3) : tetraAxes i k = (a i k:ℝ)/Real.sqrt 20 := by
  fin_cases i <;> fin_cases k <;> norm_num [tetraAxes,a,div_eq_mul_inv]

theorem total (e : Fin 6 → Bool) (k : Fin 3) :
    vsum tetraAxes e k = (z e k:ℝ)/Real.sqrt 20 := by
  unfold vsum z
  rw [Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [scale]
  cases e i <;> simp [sgn,neg_div]

theorem score_eq (e : Fin 6 → Bool) :
    vdot (vsum tetraAxes e) (vsum tetraAxes e) = (score e:ℝ)/20 := by
  unfold vdot score
  rw [Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [total,div_mul_div_comm,Real.mul_self_sqrt (by norm_num),Int.cast_mul]

theorem lengths (i : Fin 6) : vlen (tetraAxes i) = 1/Real.sqrt 10 := by
  have d : vdot (tetraAxes i) (tetraAxes i) = 1/10 := by
    unfold vdot
    simp only [scale,div_mul_div_comm,Real.mul_self_sqrt (show (0:ℝ) ≤ 20 by norm_num)]
    fin_cases i <;> norm_num [a,Fin.sum_univ_succ]
  rw [vlen,d,Real.sqrt_div (by norm_num),Real.sqrt_one]

theorem tight :
    frame (fun i => Real.sqrt 10 • tetraAxes i) (fun _ => 1) = (2 : ℝ) • 1 := by
  ext k l
  have p (i : Fin 6) : (1:ℝ) * (Real.sqrt 10 • tetraAxes i) k *
      (Real.sqrt 10 • tetraAxes i) l = (a i k:ℝ) * (a i l:ℝ) / 2 := by
    simp only [Pi.smul_apply,smul_eq_mul,scale,one_mul]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (by norm_num),div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num)]
    ring
  unfold frame
  simp only [p]
  fin_cases k <;> fin_cases l <;> norm_num [a,Fin.sum_univ_succ,Matrix.one_apply]
end Axes

namespace Axes
theorem counts :
    (Finset.univ.filter fun e => score e = 4).card = 24 ∧
    (Finset.univ.filter fun e => score e = 12).card = 16 ∧
    (Finset.univ.filter fun e => score e = 20).card = 24 ∧
    ∀ e, score e ≤ 20 := by
  decide +kernel

theorem cardEq (n : ℤ) (q : ℝ) (h : q = n/20) :
    (Finset.univ.filter fun e => vdot (vsum tetraAxes e) (vsum tetraAxes e) = q).card =
    (Finset.univ.filter fun e => score e = n).card := by
  congr 1
  apply Finset.filter_congr
  intro e _
  rw [score_eq,h]
  simp

theorem longest : biggest tetraAxes = 1 := by
  obtain ⟨_,_,c,h⟩ := counts
  apply le_antisymm
  · apply Finset.sup'_le
    intro e _
    rw [vlen,score_eq]
    have k : (score e:ℝ) ≤ 20 := by exact_mod_cast h e
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  · obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun e =>
        score e = 20).card by omega)
    have z := (Finset.mem_filter.mp he).2
    have k : vlen (vsum tetraAxes e) ≤ biggest tetraAxes :=
      Finset.le_sup' (fun s => vlen (vsum tetraAxes s)) (Finset.mem_univ e)
    rw [vlen,score_eq,z] at k
    norm_num at k
    exact k
end Axes
