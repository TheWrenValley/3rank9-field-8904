import Field8904.Cert

/-! Block 37 of 81: entries `243·37` to `243·37 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b37_00 : (List.range' (243 * 37 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b37_01 : (List.range' (243 * 37 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b37_02 : (List.range' (243 * 37 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b37_03 : (List.range' (243 * 37 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b37_04 : (List.range' (243 * 37 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b37_05 : (List.range' (243 * 37 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b37_06 : (List.range' (243 * 37 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b37_07 : (List.range' (243 * 37 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b37_08 : (List.range' (243 * 37 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b37_09 : (List.range' (243 * 37 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b37_10 : (List.range' (243 * 37 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b37_11 : (List.range' (243 * 37 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b37_12 : (List.range' (243 * 37 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b37_13 : (List.range' (243 * 37 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b37_14 : (List.range' (243 * 37 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b37_15 : (List.range' (243 * 37 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b37_16 : (List.range' (243 * 37 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b37_17 : (List.range' (243 * 37 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b37_18 : (List.range' (243 * 37 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b37_19 : (List.range' (243 * 37 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b37_20 : (List.range' (243 * 37 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b37_21 : (List.range' (243 * 37 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b37_22 : (List.range' (243 * 37 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b37_23 : (List.range' (243 * 37 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b37_24 : (List.range' (243 * 37 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b37_25 : (List.range' (243 * 37 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b37_26 : (List.range' (243 * 37 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk37 : (List.range' (243 * 37) 243).all fB = true :=
  all_blocks (243 * 37) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b37_00
    | 1, _ => b37_01
    | 2, _ => b37_02
    | 3, _ => b37_03
    | 4, _ => b37_04
    | 5, _ => b37_05
    | 6, _ => b37_06
    | 7, _ => b37_07
    | 8, _ => b37_08
    | 9, _ => b37_09
    | 10, _ => b37_10
    | 11, _ => b37_11
    | 12, _ => b37_12
    | 13, _ => b37_13
    | 14, _ => b37_14
    | 15, _ => b37_15
    | 16, _ => b37_16
    | 17, _ => b37_17
    | 18, _ => b37_18
    | 19, _ => b37_19
    | 20, _ => b37_20
    | 21, _ => b37_21
    | 22, _ => b37_22
    | 23, _ => b37_23
    | 24, _ => b37_24
    | 25, _ => b37_25
    | 26, _ => b37_26
    | n + 27, h => absurd h (by omega)

end Field8904
