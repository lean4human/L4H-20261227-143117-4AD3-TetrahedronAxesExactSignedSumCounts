import Mathlib

def vdot (u v : Fin 3 → ℝ) : ℝ := ∑ k, u k * v k
noncomputable def vlen (u : Fin 3 → ℝ) : ℝ := Real.sqrt (vdot u u)
def sgn (b : Bool) : ℝ := if b then 1 else -1
def vsum {g : ℕ} (x : Fin g → Fin 3 → ℝ) (e : Fin g → Bool) : Fin 3 → ℝ :=
  fun k => ∑ i, sgn (e i) * x i k
noncomputable def biggest {g : ℕ} (x : Fin g → Fin 3 → ℝ) : ℝ :=
  Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun e => vlen (vsum x e))
noncomputable def lengthSum {g : ℕ} (x : Fin g → Fin 3 → ℝ) : ℝ :=
  ∑ i, vlen (x i)
def quadSum {g : ℕ} (x : Fin g → Fin 3 → ℝ) : ℝ :=
  ∑ i, vdot (x i) (x i)
def frame {g : ℕ} (v : Fin g → Fin 3 → ℝ) (ell : Fin g → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun k l => ∑ i, ell i * v i k * v i l
def cut {g : ℕ} (C : Matrix (Fin g) (Fin g) ℝ) : Prop :=
  ∃ w : (Fin g → Bool) → ℝ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    ∀ i j, C i j = ∑ s, w s * sgn (s i) * sgn (s j)
def corr {g r : ℕ} (v : Fin g → Fin r → ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  fun i j => ∑ k, v i k * v j k
noncomputable def tetraAxes : Fin 6 → Fin 3 → ℝ :=
  fun i => (1 / Real.sqrt 20) •
    (![![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1],
      ![0, 1, 1], ![0, 1, -1]] i : Fin 3 → ℝ)

def wishpool_target_prop : Prop :=
  (∀ i, vlen (tetraAxes i) = 1 / Real.sqrt 10) ∧
  (let u := fun i : Fin 6 => Real.sqrt 10 • tetraAxes i
   frame u (fun _ => 1) = (2 : ℝ) • 1) ∧
  ((Finset.univ.filter fun e => vdot (vsum tetraAxes e) (vsum tetraAxes e) = 1 / 5).card = 24) ∧
  ((Finset.univ.filter fun e => vdot (vsum tetraAxes e) (vsum tetraAxes e) = 3 / 5).card = 16) ∧
  ((Finset.univ.filter fun e => vdot (vsum tetraAxes e) (vsum tetraAxes e) = 1).card = 24) ∧
  biggest tetraAxes = 1 ∧ lengthSum tetraAxes = 6 / Real.sqrt 10
