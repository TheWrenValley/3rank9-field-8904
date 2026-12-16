import Field8904.Cert

/-! Block 66 of 81: entries `243·66` to `243·66 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b66_00 : (List.range' (243 * 66 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b66_01 : (List.range' (243 * 66 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b66_02 : (List.range' (243 * 66 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b66_03 : (List.range' (243 * 66 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b66_04 : (List.range' (243 * 66 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b66_05 : (List.range' (243 * 66 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b66_06 : (List.range' (243 * 66 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b66_07 : (List.range' (243 * 66 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b66_08 : (List.range' (243 * 66 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b66_09 : (List.range' (243 * 66 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b66_10 : (List.range' (243 * 66 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b66_11 : (List.range' (243 * 66 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b66_12 : (List.range' (243 * 66 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b66_13 : (List.range' (243 * 66 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b66_14 : (List.range' (243 * 66 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b66_15 : (List.range' (243 * 66 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b66_16 : (List.range' (243 * 66 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b66_17 : (List.range' (243 * 66 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b66_18 : (List.range' (243 * 66 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b66_19 : (List.range' (243 * 66 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b66_20 : (List.range' (243 * 66 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b66_21 : (List.range' (243 * 66 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b66_22 : (List.range' (243 * 66 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b66_23 : (List.range' (243 * 66 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b66_24 : (List.range' (243 * 66 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b66_25 : (List.range' (243 * 66 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b66_26 : (List.range' (243 * 66 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk66 : (List.range' (243 * 66) 243).all fB = true :=
  all_blocks (243 * 66) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b66_00
    | 1, _ => b66_01
    | 2, _ => b66_02
    | 3, _ => b66_03
    | 4, _ => b66_04
    | 5, _ => b66_05
    | 6, _ => b66_06
    | 7, _ => b66_07
    | 8, _ => b66_08
    | 9, _ => b66_09
    | 10, _ => b66_10
    | 11, _ => b66_11
    | 12, _ => b66_12
    | 13, _ => b66_13
    | 14, _ => b66_14
    | 15, _ => b66_15
    | 16, _ => b66_16
    | 17, _ => b66_17
    | 18, _ => b66_18
    | 19, _ => b66_19
    | 20, _ => b66_20
    | 21, _ => b66_21
    | 22, _ => b66_22
    | 23, _ => b66_23
    | 24, _ => b66_24
    | 25, _ => b66_25
    | 26, _ => b66_26
    | n + 27, h => absurd h (by omega)

end Field8904
