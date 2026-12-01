module

public import QuenchCerts.BaseGraphsCommon

/-
  QuenchCerts/BaseGraphs0.lean — Pure kernel `by decide` evaluations for shard 0/4
  of the 35 canonical 2-colored base graphs (zero `native_decide`, zero `sorry`).
-/

@[expose] public section


namespace QuenchCerts

theorem g0_r : eval2gWalsh true 32767 0 = 0 := by decide
theorem g0_b : eval2gWalsh false 32767 0 = 1575463915416772448157039401724764 := by decide
theorem g4_r : eval2gWalsh true 16999 15768 = 1592128056836562048 := by decide
theorem g4_b : eval2gWalsh false 16999 15768 = 358966635094973312 := by decide
theorem g8_r : eval2gWalsh true 5905 10412 = 8928605562723840 := by decide
theorem g8_b : eval2gWalsh false 5905 10412 = -397649300152064 := by decide
theorem g12_r : eval2gWalsh true 35 476 = 0 := by decide
theorem g12_b : eval2gWalsh false 35 476 = 37356462080 := by decide
theorem g16_r : eval2gWalsh true 4144 1728 = -52768622592 := by decide
theorem g16_b : eval2gWalsh false 4144 1728 = -291346432 := by decide
theorem g20_r : eval2gWalsh true 36 579 = -842612736 := by decide
theorem g20_b : eval2gWalsh false 36 579 = -5783552 := by decide
theorem g24_r : eval2gWalsh true 40 9686 = 210653184 := by decide
theorem g24_b : eval2gWalsh false 40 9686 = 1445888 := by decide
theorem g28_r : eval2gWalsh true 1 510 = 0 := by decide
theorem g28_b : eval2gWalsh false 1 510 = 7405568 := by decide
theorem g32_r : eval2gWalsh true 0 615 = -262144 := by decide
theorem g32_b : eval2gWalsh false 0 615 = -262144 := by decide

end QuenchCerts
