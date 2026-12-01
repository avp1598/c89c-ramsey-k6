module

public import QuenchCerts.BaseGraphsCommon

/-
  QuenchCerts/BaseGraphs3.lean — Pure kernel `by decide` evaluations for shard 3/4
  of the 35 canonical 2-colored base graphs (zero `native_decide`, zero `sorry`).
-/

@[expose] public section


namespace QuenchCerts

theorem g3_r : eval2gWalsh true 6451 204 = -647903164982206080 := by decide
theorem g3_b : eval2gWalsh false 6451 204 = 305717757490551680 := by decide
theorem g7_r : eval2gWalsh true 5905 102 = -12637030668029184 := by decide
theorem g7_b : eval2gWalsh false 5905 102 = 4635002307003904 := by decide
theorem g11_r : eval2gWalsh true 35 0 = 251165392896 := by decide
theorem g11_b : eval2gWalsh false 35 0 = 140416974848 := by decide
theorem g15_r : eval2gWalsh true 4144 0 = 257539074048 := by decide
theorem g15_b : eval2gWalsh false 4144 0 = 134043293696 := by decide
theorem g19_r : eval2gWalsh true 36 0 = 4112400384 := by decide
theorem g19_b : eval2gWalsh false 36 0 = 2660909056 := by decide
theorem g23_r : eval2gWalsh true 40 8533 = -1028100096 := by decide
theorem g23_b : eval2gWalsh false 40 8533 = -665227264 := by decide
theorem g27_r : eval2gWalsh true 1 5646 = -16416768 := by decide
theorem g27_b : eval2gWalsh false 1 5646 = -13205504 := by decide
theorem g31_r : eval2gWalsh true 0 0 = 1048576 := by decide
theorem g31_b : eval2gWalsh false 0 0 = 1048576 := by decide

end QuenchCerts
