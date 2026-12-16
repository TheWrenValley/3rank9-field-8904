import Field8904.Cert

/-! Block 17 of 81: entries `243·17` to `243·17 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b17_00 : (List.range' (243 * 17 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b17_01 : (List.range' (243 * 17 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b17_02 : (List.range' (243 * 17 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b17_03 : (List.range' (243 * 17 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b17_04 : (List.range' (243 * 17 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b17_05 : (List.range' (243 * 17 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b17_06 : (List.range' (243 * 17 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b17_07 : (List.range' (243 * 17 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b17_08 : (List.range' (243 * 17 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b17_09 : (List.range' (243 * 17 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b17_10 : (List.range' (243 * 17 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b17_11 : (List.range' (243 * 17 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b17_12 : (List.range' (243 * 17 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b17_13 : (List.range' (243 * 17 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b17_14 : (List.range' (243 * 17 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b17_15 : (List.range' (243 * 17 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b17_16 : (List.range' (243 * 17 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b17_17 : (List.range' (243 * 17 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b17_18 : (List.range' (243 * 17 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b17_19 : (List.range' (243 * 17 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b17_20 : (List.range' (243 * 17 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b17_21 : (List.range' (243 * 17 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b17_22 : (List.range' (243 * 17 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b17_23 : (List.range' (243 * 17 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b17_24 : (List.range' (243 * 17 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b17_25 : (List.range' (243 * 17 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b17_26 : (List.range' (243 * 17 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk17 : (List.range' (243 * 17) 243).all fB = true :=
  all_blocks (243 * 17) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b17_00
    | 1, _ => b17_01
    | 2, _ => b17_02
    | 3, _ => b17_03
    | 4, _ => b17_04
    | 5, _ => b17_05
    | 6, _ => b17_06
    | 7, _ => b17_07
    | 8, _ => b17_08
    | 9, _ => b17_09
    | 10, _ => b17_10
    | 11, _ => b17_11
    | 12, _ => b17_12
    | 13, _ => b17_13
    | 14, _ => b17_14
    | 15, _ => b17_15
    | 16, _ => b17_16
    | 17, _ => b17_17
    | 18, _ => b17_18
    | 19, _ => b17_19
    | 20, _ => b17_20
    | 21, _ => b17_21
    | 22, _ => b17_22
    | 23, _ => b17_23
    | 24, _ => b17_24
    | 25, _ => b17_25
    | 26, _ => b17_26
    | n + 27, h => absurd h (by omega)

end Field8904
