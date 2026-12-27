module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp

public section

/-! Erdős 998. For an irrational rotation, the visit discrepancy of a half-open interval is eventually bounded exactly when its length is an integer linear combination of the rotation angle and one. Both endpoints can lie outside the orbit. The proof also characterizes the allowed return windows for tolerances up to one third and bounds the discrepancy by the tolerance divided by the window width. -/

open Finset
noncomputable section
namespace Book998

/-- Number of visits to [u,v) at times 1 through n. -/
def hits (a u v : ℝ) (n : ℕ) : ℕ :=
  ((range n).filter (fun i : ℕ => u ≤ Int.fract (((i:ℝ)+1)*a) ∧
    Int.fract (((i:ℝ)+1)*a) < v)).card

/-- Visit count minus n times the interval length. -/
def D (a u v : ℝ) (n : ℕ) : ℝ := hits a u v n - (n:ℝ)*(v-u)
/-- Uniform absolute bound from some time onward. -/
def Bounded (a u v : ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, |D a u v n| ≤ C

/-- Each right return of width δ makes kL lie within c of an integer. -/
def Window (a L δ c : ℝ) : Prop :=
  ∀ k : ℕ, Int.fract (k*a) < δ → ∃ w : ℤ, |(k:ℝ)*L-w| < c

theorem erdos_998 {a u v : ℝ} (ha : Irrational a)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Bounded a u v ↔ ∃ z b : ℤ, v-u = (z:ℝ)*a+b := by
  sorry

theorem both_endpoints :
    ∃ a u v : ℝ, Irrational a ∧ 0 < u ∧ u < v ∧ v < 1 ∧
      (∀ n : ℕ, |D a u v n| ≤ 1) ∧ (¬ ∃ z : ℤ, u = Int.fract ((z:ℝ)*a)) ∧
      (¬ ∃ z : ℤ, v = Int.fract ((z:ℝ)*a)) := by
  sorry

theorem window_iff {a L δ c : ℝ} (ha : Irrational a) (hd : 0 < δ)
    (pc : 0 < c) (hc : c ≤ 1/3) :
    Window a L δ c ↔ ∃ z b : ℤ, L = (z:ℝ)*a+b ∧ |(z:ℝ)| * δ ≤ c := by
  sorry

theorem discrepancy_of_window {a u v δ c : ℝ} (ha : Irrational a)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) (hd : 0 < δ)
    (pc : 0 < c) (hc : c ≤ 1/3) (test : Window a (v-u) δ c) (n : ℕ) :
    |D a u v n| ≤ c/δ := by
  sorry

end Book998
end
