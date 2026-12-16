import Field8904.Cert

/-! Block 26 of 81: entries `243·26` to `243·26 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b26_00 : (List.range' (243 * 26 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b26_01 : (List.range' (243 * 26 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b26_02 : (List.range' (243 * 26 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b26_03 : (List.range' (243 * 26 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b26_04 : (List.range' (243 * 26 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b26_05 : (List.range' (243 * 26 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b26_06 : (List.range' (243 * 26 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b26_07 : (List.range' (243 * 26 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b26_08 : (List.range' (243 * 26 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b26_09 : (List.range' (243 * 26 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b26_10 : (List.range' (243 * 26 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b26_11 : (List.range' (243 * 26 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b26_12 : (List.range' (243 * 26 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b26_13 : (List.range' (243 * 26 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b26_14 : (List.range' (243 * 26 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b26_15 : (List.range' (243 * 26 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b26_16 : (List.range' (243 * 26 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b26_17 : (List.range' (243 * 26 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b26_18 : (List.range' (243 * 26 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b26_19 : (List.range' (243 * 26 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b26_20 : (List.range' (243 * 26 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b26_21 : (List.range' (243 * 26 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b26_22 : (List.range' (243 * 26 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b26_23 : (List.range' (243 * 26 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b26_24 : (List.range' (243 * 26 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b26_25 : (List.range' (243 * 26 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b26_26 : (List.range' (243 * 26 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk26 : (List.range' (243 * 26) 243).all fB = true :=
  all_blocks (243 * 26) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b26_00
    | 1, _ => b26_01
    | 2, _ => b26_02
    | 3, _ => b26_03
    | 4, _ => b26_04
    | 5, _ => b26_05
    | 6, _ => b26_06
    | 7, _ => b26_07
    | 8, _ => b26_08
    | 9, _ => b26_09
    | 10, _ => b26_10
    | 11, _ => b26_11
    | 12, _ => b26_12
    | 13, _ => b26_13
    | 14, _ => b26_14
    | 15, _ => b26_15
    | 16, _ => b26_16
    | 17, _ => b26_17
    | 18, _ => b26_18
    | 19, _ => b26_19
    | 20, _ => b26_20
    | 21, _ => b26_21
    | 22, _ => b26_22
    | 23, _ => b26_23
    | 24, _ => b26_24
    | 25, _ => b26_25
    | 26, _ => b26_26
    | n + 27, h => absurd h (by omega)

end Field8904
