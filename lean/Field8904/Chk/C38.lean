import Field8904.Cert

/-! Block 38 of 81: entries `243·38` to `243·38 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b38_00 : (List.range' (243 * 38 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b38_01 : (List.range' (243 * 38 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b38_02 : (List.range' (243 * 38 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b38_03 : (List.range' (243 * 38 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b38_04 : (List.range' (243 * 38 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b38_05 : (List.range' (243 * 38 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b38_06 : (List.range' (243 * 38 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b38_07 : (List.range' (243 * 38 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b38_08 : (List.range' (243 * 38 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b38_09 : (List.range' (243 * 38 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b38_10 : (List.range' (243 * 38 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b38_11 : (List.range' (243 * 38 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b38_12 : (List.range' (243 * 38 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b38_13 : (List.range' (243 * 38 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b38_14 : (List.range' (243 * 38 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b38_15 : (List.range' (243 * 38 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b38_16 : (List.range' (243 * 38 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b38_17 : (List.range' (243 * 38 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b38_18 : (List.range' (243 * 38 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b38_19 : (List.range' (243 * 38 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b38_20 : (List.range' (243 * 38 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b38_21 : (List.range' (243 * 38 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b38_22 : (List.range' (243 * 38 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b38_23 : (List.range' (243 * 38 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b38_24 : (List.range' (243 * 38 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b38_25 : (List.range' (243 * 38 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b38_26 : (List.range' (243 * 38 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk38 : (List.range' (243 * 38) 243).all fB = true :=
  all_blocks (243 * 38) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b38_00
    | 1, _ => b38_01
    | 2, _ => b38_02
    | 3, _ => b38_03
    | 4, _ => b38_04
    | 5, _ => b38_05
    | 6, _ => b38_06
    | 7, _ => b38_07
    | 8, _ => b38_08
    | 9, _ => b38_09
    | 10, _ => b38_10
    | 11, _ => b38_11
    | 12, _ => b38_12
    | 13, _ => b38_13
    | 14, _ => b38_14
    | 15, _ => b38_15
    | 16, _ => b38_16
    | 17, _ => b38_17
    | 18, _ => b38_18
    | 19, _ => b38_19
    | 20, _ => b38_20
    | 21, _ => b38_21
    | 22, _ => b38_22
    | 23, _ => b38_23
    | 24, _ => b38_24
    | 25, _ => b38_25
    | 26, _ => b38_26
    | n + 27, h => absurd h (by omega)

end Field8904
