import MyLib

theorem p2 (a b : Nat) (h : a ≤ b) : MyLib.double a ≤ MyLib.double b :=
  MyLib.double_mono h
