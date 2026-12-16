import Field8904.Cert

/-! Block 32 of 81: entries `243·32` to `243·32 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b32_00 : (List.range' (243 * 32 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b32_01 : (List.range' (243 * 32 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b32_02 : (List.range' (243 * 32 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b32_03 : (List.range' (243 * 32 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b32_04 : (List.range' (243 * 32 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b32_05 : (List.range' (243 * 32 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b32_06 : (List.range' (243 * 32 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b32_07 : (List.range' (243 * 32 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b32_08 : (List.range' (243 * 32 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b32_09 : (List.range' (243 * 32 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b32_10 : (List.range' (243 * 32 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b32_11 : (List.range' (243 * 32 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b32_12 : (List.range' (243 * 32 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b32_13 : (List.range' (243 * 32 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b32_14 : (List.range' (243 * 32 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b32_15 : (List.range' (243 * 32 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b32_16 : (List.range' (243 * 32 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b32_17 : (List.range' (243 * 32 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b32_18 : (List.range' (243 * 32 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b32_19 : (List.range' (243 * 32 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b32_20 : (List.range' (243 * 32 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b32_21 : (List.range' (243 * 32 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b32_22 : (List.range' (243 * 32 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b32_23 : (List.range' (243 * 32 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b32_24 : (List.range' (243 * 32 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b32_25 : (List.range' (243 * 32 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b32_26 : (List.range' (243 * 32 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk32 : (List.range' (243 * 32) 243).all fB = true :=
  all_blocks (243 * 32) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b32_00
    | 1, _ => b32_01
    | 2, _ => b32_02
    | 3, _ => b32_03
    | 4, _ => b32_04
    | 5, _ => b32_05
    | 6, _ => b32_06
    | 7, _ => b32_07
    | 8, _ => b32_08
    | 9, _ => b32_09
    | 10, _ => b32_10
    | 11, _ => b32_11
    | 12, _ => b32_12
    | 13, _ => b32_13
    | 14, _ => b32_14
    | 15, _ => b32_15
    | 16, _ => b32_16
    | 17, _ => b32_17
    | 18, _ => b32_18
    | 19, _ => b32_19
    | 20, _ => b32_20
    | 21, _ => b32_21
    | 22, _ => b32_22
    | 23, _ => b32_23
    | 24, _ => b32_24
    | 25, _ => b32_25
    | 26, _ => b32_26
    | n + 27, h => absurd h (by omega)

end Field8904
