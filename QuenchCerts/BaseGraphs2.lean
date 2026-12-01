module

public import QuenchCerts.BaseGraphsCommon

/-
  QuenchCerts/BaseGraphs2.lean — Pure kernel `by decide` evaluations for shard 2/4
  of the 35 canonical 2-colored base graphs (zero `native_decide`, zero `sorry`).
-/

@[expose] public section


namespace QuenchCerts

theorem g2_r : eval2gWalsh true 6451 0 = 3099559176555993216 := by decide
theorem g2_b : eval2gWalsh false 6451 0 = 1601715336229963136 := by decide
theorem g6_r : eval2gWalsh true 5905 0 = 60161642635919616 := by decide
theorem g6_b : eval2gWalsh false 5905 0 = 18803526711906304 := by decide
theorem g10_r : eval2gWalsh true 4131 204 = -3256183584768 := by decide
theorem g10_b : eval2gWalsh false 4131 204 = 883743920128 := by decide
theorem g14_r : eval2gWalsh true 35 32732 = 62791348224 := by decide
theorem g14_b : eval2gWalsh false 35 32732 = -15020343296 := by decide
theorem g18_r : eval2gWalsh true 16420 16347 = 73833289728 := by decide
theorem g18_b : eval2gWalsh false 16420 16347 = 6331983872 := by decide
theorem g22_r : eval2gWalsh true 36 15834 = 421306368 := by decide
theorem g22_b : eval2gWalsh false 36 15834 = 330588160 := by decide
theorem g26_r : eval2gWalsh true 1 238 = 0 := by decide
theorem g26_b : eval2gWalsh false 1 238 = 7405568 := by decide
theorem g30_r : eval2gWalsh true 1 32766 = 16416768 := by decide
theorem g30_b : eval2gWalsh false 1 32766 = -9011200 := by decide
theorem g34_r : eval2gWalsh true 0 6654 = 65536 := by decide
theorem g34_b : eval2gWalsh false 0 6654 = 65536 := by decide

end QuenchCerts
