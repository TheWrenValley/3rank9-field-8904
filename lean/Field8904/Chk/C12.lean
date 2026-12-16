import Field8904.Cert

/-! Block 12 of 81: entries `243·12` to `243·12 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b12_00 : (List.range' (243 * 12 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b12_01 : (List.range' (243 * 12 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b12_02 : (List.range' (243 * 12 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b12_03 : (List.range' (243 * 12 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b12_04 : (List.range' (243 * 12 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b12_05 : (List.range' (243 * 12 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b12_06 : (List.range' (243 * 12 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b12_07 : (List.range' (243 * 12 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b12_08 : (List.range' (243 * 12 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b12_09 : (List.range' (243 * 12 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b12_10 : (List.range' (243 * 12 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b12_11 : (List.range' (243 * 12 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b12_12 : (List.range' (243 * 12 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b12_13 : (List.range' (243 * 12 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b12_14 : (List.range' (243 * 12 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b12_15 : (List.range' (243 * 12 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b12_16 : (List.range' (243 * 12 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b12_17 : (List.range' (243 * 12 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b12_18 : (List.range' (243 * 12 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b12_19 : (List.range' (243 * 12 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b12_20 : (List.range' (243 * 12 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b12_21 : (List.range' (243 * 12 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b12_22 : (List.range' (243 * 12 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b12_23 : (List.range' (243 * 12 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b12_24 : (List.range' (243 * 12 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b12_25 : (List.range' (243 * 12 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b12_26 : (List.range' (243 * 12 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk12 : (List.range' (243 * 12) 243).all fB = true :=
  all_blocks (243 * 12) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b12_00
    | 1, _ => b12_01
    | 2, _ => b12_02
    | 3, _ => b12_03
    | 4, _ => b12_04
    | 5, _ => b12_05
    | 6, _ => b12_06
    | 7, _ => b12_07
    | 8, _ => b12_08
    | 9, _ => b12_09
    | 10, _ => b12_10
    | 11, _ => b12_11
    | 12, _ => b12_12
    | 13, _ => b12_13
    | 14, _ => b12_14
    | 15, _ => b12_15
    | 16, _ => b12_16
    | 17, _ => b12_17
    | 18, _ => b12_18
    | 19, _ => b12_19
    | 20, _ => b12_20
    | 21, _ => b12_21
    | 22, _ => b12_22
    | 23, _ => b12_23
    | 24, _ => b12_24
    | 25, _ => b12_25
    | 26, _ => b12_26
    | n + 27, h => absurd h (by omega)

end Field8904
