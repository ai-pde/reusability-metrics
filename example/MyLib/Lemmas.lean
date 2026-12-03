import MyLib.Basic

namespace MyLib

theorem double_add (a b : Nat) : double (a + b) = double a + double b := by
  rw [double_eq, double_eq, double_eq]; omega

theorem double_mono {a b : Nat} (h : a ≤ b) : double a ≤ double b := by
  rw [double_eq, double_eq]; omega

/-- Used by no problem. -/
theorem double_zero : double 0 = 0 := rfl

end MyLib

/-- Outside the `MyLib` namespace, but compiled from a library module: still library. -/
theorem Nat.le_double (n : Nat) : n ≤ MyLib.double n := by
  unfold MyLib.double; omega
