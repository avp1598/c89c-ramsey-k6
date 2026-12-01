module

public import QuenchCerts.BaseGraphsCommon

/-
  QuenchCerts/BaseGraphs1.lean — Pure kernel `by decide` evaluations for shard 1/4
  of the 35 canonical 2-colored base graphs (zero `native_decide`, zero `sorry`).
-/

@[expose] public section


namespace QuenchCerts

theorem g1_r : eval2gWalsh true 5871 0 = 172072696761639638570880 := by decide
theorem g1_b : eval2gWalsh false 5871 0 = 694699099344520952753344 := by decide
theorem g5_r : eval2gWalsh true 615 0 = 49493958907081728 := by decide
theorem g5_b : eval2gWalsh false 615 0 = 31795837940048896 := by decide
theorem g9_r : eval2gWalsh true 4131 0 = 15729232730112 := by decide
theorem g9_b : eval2gWalsh false 4131 0 = 7073505107968 := by decide
theorem g13_r : eval2gWalsh true 137 10774 = -62791348224 := by decide
theorem g13_b : eval2gWalsh false 137 10774 = -35104243712 := by decide
theorem g17_r : eval2gWalsh true 4144 4035 = 11041941504 := by decide
theorem g17_b : eval2gWalsh false 4144 4035 = 26314520576 := by decide
theorem g21_r : eval2gWalsh true 36 3459 = 0 := by decide
theorem g21_b : eval2gWalsh false 36 3459 = 373055488 := by decide
theorem g25_r : eval2gWalsh true 1 0 = 65667072 := by decide
theorem g25_b : eval2gWalsh false 1 0 = 52822016 := by decide
theorem g29_r : eval2gWalsh true 8 11104 = -16416768 := by decide
theorem g29_b : eval2gWalsh false 8 11104 = -13205504 := by decide
theorem g33_r : eval2gWalsh true 0 15870 = 65536 := by decide
theorem g33_b : eval2gWalsh false 0 15870 = 65536 := by decide

end QuenchCerts
