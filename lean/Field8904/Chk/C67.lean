import Field8904.Cert

/-! Block 67 of 81: entries `243·67` to `243·67 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b67_00 : (List.range' (243 * 67 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b67_01 : (List.range' (243 * 67 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b67_02 : (List.range' (243 * 67 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b67_03 : (List.range' (243 * 67 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b67_04 : (List.range' (243 * 67 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b67_05 : (List.range' (243 * 67 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b67_06 : (List.range' (243 * 67 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b67_07 : (List.range' (243 * 67 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b67_08 : (List.range' (243 * 67 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b67_09 : (List.range' (243 * 67 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b67_10 : (List.range' (243 * 67 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b67_11 : (List.range' (243 * 67 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b67_12 : (List.range' (243 * 67 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b67_13 : (List.range' (243 * 67 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b67_14 : (List.range' (243 * 67 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b67_15 : (List.range' (243 * 67 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b67_16 : (List.range' (243 * 67 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b67_17 : (List.range' (243 * 67 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b67_18 : (List.range' (243 * 67 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b67_19 : (List.range' (243 * 67 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b67_20 : (List.range' (243 * 67 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b67_21 : (List.range' (243 * 67 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b67_22 : (List.range' (243 * 67 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b67_23 : (List.range' (243 * 67 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b67_24 : (List.range' (243 * 67 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b67_25 : (List.range' (243 * 67 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b67_26 : (List.range' (243 * 67 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk67 : (List.range' (243 * 67) 243).all fB = true :=
  all_blocks (243 * 67) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b67_00
    | 1, _ => b67_01
    | 2, _ => b67_02
    | 3, _ => b67_03
    | 4, _ => b67_04
    | 5, _ => b67_05
    | 6, _ => b67_06
    | 7, _ => b67_07
    | 8, _ => b67_08
    | 9, _ => b67_09
    | 10, _ => b67_10
    | 11, _ => b67_11
    | 12, _ => b67_12
    | 13, _ => b67_13
    | 14, _ => b67_14
    | 15, _ => b67_15
    | 16, _ => b67_16
    | 17, _ => b67_17
    | 18, _ => b67_18
    | 19, _ => b67_19
    | 20, _ => b67_20
    | 21, _ => b67_21
    | 22, _ => b67_22
    | 23, _ => b67_23
    | 24, _ => b67_24
    | 25, _ => b67_25
    | 26, _ => b67_26
    | n + 27, h => absurd h (by omega)

end Field8904
