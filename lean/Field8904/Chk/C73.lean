import Field8904.Cert

/-! Block 73 of 81: entries `243·73` to `243·73 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b73_00 : (List.range' (243 * 73 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b73_01 : (List.range' (243 * 73 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b73_02 : (List.range' (243 * 73 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b73_03 : (List.range' (243 * 73 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b73_04 : (List.range' (243 * 73 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b73_05 : (List.range' (243 * 73 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b73_06 : (List.range' (243 * 73 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b73_07 : (List.range' (243 * 73 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b73_08 : (List.range' (243 * 73 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b73_09 : (List.range' (243 * 73 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b73_10 : (List.range' (243 * 73 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b73_11 : (List.range' (243 * 73 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b73_12 : (List.range' (243 * 73 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b73_13 : (List.range' (243 * 73 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b73_14 : (List.range' (243 * 73 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b73_15 : (List.range' (243 * 73 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b73_16 : (List.range' (243 * 73 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b73_17 : (List.range' (243 * 73 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b73_18 : (List.range' (243 * 73 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b73_19 : (List.range' (243 * 73 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b73_20 : (List.range' (243 * 73 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b73_21 : (List.range' (243 * 73 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b73_22 : (List.range' (243 * 73 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b73_23 : (List.range' (243 * 73 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b73_24 : (List.range' (243 * 73 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b73_25 : (List.range' (243 * 73 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b73_26 : (List.range' (243 * 73 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk73 : (List.range' (243 * 73) 243).all fB = true :=
  all_blocks (243 * 73) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b73_00
    | 1, _ => b73_01
    | 2, _ => b73_02
    | 3, _ => b73_03
    | 4, _ => b73_04
    | 5, _ => b73_05
    | 6, _ => b73_06
    | 7, _ => b73_07
    | 8, _ => b73_08
    | 9, _ => b73_09
    | 10, _ => b73_10
    | 11, _ => b73_11
    | 12, _ => b73_12
    | 13, _ => b73_13
    | 14, _ => b73_14
    | 15, _ => b73_15
    | 16, _ => b73_16
    | 17, _ => b73_17
    | 18, _ => b73_18
    | 19, _ => b73_19
    | 20, _ => b73_20
    | 21, _ => b73_21
    | 22, _ => b73_22
    | 23, _ => b73_23
    | 24, _ => b73_24
    | 25, _ => b73_25
    | 26, _ => b73_26
    | n + 27, h => absurd h (by omega)

end Field8904
