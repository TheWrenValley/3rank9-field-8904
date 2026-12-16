import Field8904.Cert

/-! Block 58 of 81: entries `243·58` to `243·58 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b58_00 : (List.range' (243 * 58 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b58_01 : (List.range' (243 * 58 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b58_02 : (List.range' (243 * 58 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b58_03 : (List.range' (243 * 58 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b58_04 : (List.range' (243 * 58 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b58_05 : (List.range' (243 * 58 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b58_06 : (List.range' (243 * 58 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b58_07 : (List.range' (243 * 58 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b58_08 : (List.range' (243 * 58 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b58_09 : (List.range' (243 * 58 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b58_10 : (List.range' (243 * 58 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b58_11 : (List.range' (243 * 58 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b58_12 : (List.range' (243 * 58 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b58_13 : (List.range' (243 * 58 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b58_14 : (List.range' (243 * 58 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b58_15 : (List.range' (243 * 58 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b58_16 : (List.range' (243 * 58 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b58_17 : (List.range' (243 * 58 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b58_18 : (List.range' (243 * 58 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b58_19 : (List.range' (243 * 58 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b58_20 : (List.range' (243 * 58 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b58_21 : (List.range' (243 * 58 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b58_22 : (List.range' (243 * 58 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b58_23 : (List.range' (243 * 58 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b58_24 : (List.range' (243 * 58 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b58_25 : (List.range' (243 * 58 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b58_26 : (List.range' (243 * 58 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk58 : (List.range' (243 * 58) 243).all fB = true :=
  all_blocks (243 * 58) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b58_00
    | 1, _ => b58_01
    | 2, _ => b58_02
    | 3, _ => b58_03
    | 4, _ => b58_04
    | 5, _ => b58_05
    | 6, _ => b58_06
    | 7, _ => b58_07
    | 8, _ => b58_08
    | 9, _ => b58_09
    | 10, _ => b58_10
    | 11, _ => b58_11
    | 12, _ => b58_12
    | 13, _ => b58_13
    | 14, _ => b58_14
    | 15, _ => b58_15
    | 16, _ => b58_16
    | 17, _ => b58_17
    | 18, _ => b58_18
    | 19, _ => b58_19
    | 20, _ => b58_20
    | 21, _ => b58_21
    | 22, _ => b58_22
    | 23, _ => b58_23
    | 24, _ => b58_24
    | 25, _ => b58_25
    | 26, _ => b58_26
    | n + 27, h => absurd h (by omega)

end Field8904
