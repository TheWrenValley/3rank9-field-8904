import Field8904.Cert

/-! Block 79 of 81: entries `243·79` to `243·79 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b79_00 : (List.range' (243 * 79 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b79_01 : (List.range' (243 * 79 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b79_02 : (List.range' (243 * 79 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b79_03 : (List.range' (243 * 79 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b79_04 : (List.range' (243 * 79 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b79_05 : (List.range' (243 * 79 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b79_06 : (List.range' (243 * 79 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b79_07 : (List.range' (243 * 79 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b79_08 : (List.range' (243 * 79 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b79_09 : (List.range' (243 * 79 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b79_10 : (List.range' (243 * 79 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b79_11 : (List.range' (243 * 79 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b79_12 : (List.range' (243 * 79 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b79_13 : (List.range' (243 * 79 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b79_14 : (List.range' (243 * 79 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b79_15 : (List.range' (243 * 79 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b79_16 : (List.range' (243 * 79 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b79_17 : (List.range' (243 * 79 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b79_18 : (List.range' (243 * 79 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b79_19 : (List.range' (243 * 79 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b79_20 : (List.range' (243 * 79 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b79_21 : (List.range' (243 * 79 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b79_22 : (List.range' (243 * 79 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b79_23 : (List.range' (243 * 79 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b79_24 : (List.range' (243 * 79 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b79_25 : (List.range' (243 * 79 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b79_26 : (List.range' (243 * 79 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk79 : (List.range' (243 * 79) 243).all fB = true :=
  all_blocks (243 * 79) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b79_00
    | 1, _ => b79_01
    | 2, _ => b79_02
    | 3, _ => b79_03
    | 4, _ => b79_04
    | 5, _ => b79_05
    | 6, _ => b79_06
    | 7, _ => b79_07
    | 8, _ => b79_08
    | 9, _ => b79_09
    | 10, _ => b79_10
    | 11, _ => b79_11
    | 12, _ => b79_12
    | 13, _ => b79_13
    | 14, _ => b79_14
    | 15, _ => b79_15
    | 16, _ => b79_16
    | 17, _ => b79_17
    | 18, _ => b79_18
    | 19, _ => b79_19
    | 20, _ => b79_20
    | 21, _ => b79_21
    | 22, _ => b79_22
    | 23, _ => b79_23
    | 24, _ => b79_24
    | 25, _ => b79_25
    | 26, _ => b79_26
    | n + 27, h => absurd h (by omega)

end Field8904
