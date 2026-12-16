import Field8904.Cert

/-! Block 20 of 81: entries `243·20` to `243·20 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b20_00 : (List.range' (243 * 20 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b20_01 : (List.range' (243 * 20 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b20_02 : (List.range' (243 * 20 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b20_03 : (List.range' (243 * 20 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b20_04 : (List.range' (243 * 20 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b20_05 : (List.range' (243 * 20 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b20_06 : (List.range' (243 * 20 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b20_07 : (List.range' (243 * 20 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b20_08 : (List.range' (243 * 20 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b20_09 : (List.range' (243 * 20 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b20_10 : (List.range' (243 * 20 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b20_11 : (List.range' (243 * 20 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b20_12 : (List.range' (243 * 20 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b20_13 : (List.range' (243 * 20 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b20_14 : (List.range' (243 * 20 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b20_15 : (List.range' (243 * 20 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b20_16 : (List.range' (243 * 20 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b20_17 : (List.range' (243 * 20 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b20_18 : (List.range' (243 * 20 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b20_19 : (List.range' (243 * 20 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b20_20 : (List.range' (243 * 20 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b20_21 : (List.range' (243 * 20 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b20_22 : (List.range' (243 * 20 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b20_23 : (List.range' (243 * 20 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b20_24 : (List.range' (243 * 20 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b20_25 : (List.range' (243 * 20 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b20_26 : (List.range' (243 * 20 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk20 : (List.range' (243 * 20) 243).all fB = true :=
  all_blocks (243 * 20) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b20_00
    | 1, _ => b20_01
    | 2, _ => b20_02
    | 3, _ => b20_03
    | 4, _ => b20_04
    | 5, _ => b20_05
    | 6, _ => b20_06
    | 7, _ => b20_07
    | 8, _ => b20_08
    | 9, _ => b20_09
    | 10, _ => b20_10
    | 11, _ => b20_11
    | 12, _ => b20_12
    | 13, _ => b20_13
    | 14, _ => b20_14
    | 15, _ => b20_15
    | 16, _ => b20_16
    | 17, _ => b20_17
    | 18, _ => b20_18
    | 19, _ => b20_19
    | 20, _ => b20_20
    | 21, _ => b20_21
    | 22, _ => b20_22
    | 23, _ => b20_23
    | 24, _ => b20_24
    | 25, _ => b20_25
    | 26, _ => b20_26
    | n + 27, h => absurd h (by omega)

end Field8904
