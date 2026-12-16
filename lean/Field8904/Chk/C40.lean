import Field8904.Cert

/-! Block 40 of 81: entries `243·40` to `243·40 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b40_00 : (List.range' (243 * 40 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b40_01 : (List.range' (243 * 40 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b40_02 : (List.range' (243 * 40 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b40_03 : (List.range' (243 * 40 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b40_04 : (List.range' (243 * 40 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b40_05 : (List.range' (243 * 40 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b40_06 : (List.range' (243 * 40 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b40_07 : (List.range' (243 * 40 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b40_08 : (List.range' (243 * 40 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b40_09 : (List.range' (243 * 40 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b40_10 : (List.range' (243 * 40 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b40_11 : (List.range' (243 * 40 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b40_12 : (List.range' (243 * 40 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b40_13 : (List.range' (243 * 40 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b40_14 : (List.range' (243 * 40 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b40_15 : (List.range' (243 * 40 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b40_16 : (List.range' (243 * 40 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b40_17 : (List.range' (243 * 40 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b40_18 : (List.range' (243 * 40 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b40_19 : (List.range' (243 * 40 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b40_20 : (List.range' (243 * 40 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b40_21 : (List.range' (243 * 40 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b40_22 : (List.range' (243 * 40 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b40_23 : (List.range' (243 * 40 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b40_24 : (List.range' (243 * 40 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b40_25 : (List.range' (243 * 40 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b40_26 : (List.range' (243 * 40 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk40 : (List.range' (243 * 40) 243).all fB = true :=
  all_blocks (243 * 40) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b40_00
    | 1, _ => b40_01
    | 2, _ => b40_02
    | 3, _ => b40_03
    | 4, _ => b40_04
    | 5, _ => b40_05
    | 6, _ => b40_06
    | 7, _ => b40_07
    | 8, _ => b40_08
    | 9, _ => b40_09
    | 10, _ => b40_10
    | 11, _ => b40_11
    | 12, _ => b40_12
    | 13, _ => b40_13
    | 14, _ => b40_14
    | 15, _ => b40_15
    | 16, _ => b40_16
    | 17, _ => b40_17
    | 18, _ => b40_18
    | 19, _ => b40_19
    | 20, _ => b40_20
    | 21, _ => b40_21
    | 22, _ => b40_22
    | 23, _ => b40_23
    | 24, _ => b40_24
    | 25, _ => b40_25
    | 26, _ => b40_26
    | n + 27, h => absurd h (by omega)

end Field8904
