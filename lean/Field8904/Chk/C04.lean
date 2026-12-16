import Field8904.Cert

/-! Block 4 of 81: entries `243·4` to `243·4 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b04_00 : (List.range' (243 * 4 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b04_01 : (List.range' (243 * 4 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b04_02 : (List.range' (243 * 4 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b04_03 : (List.range' (243 * 4 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b04_04 : (List.range' (243 * 4 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b04_05 : (List.range' (243 * 4 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b04_06 : (List.range' (243 * 4 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b04_07 : (List.range' (243 * 4 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b04_08 : (List.range' (243 * 4 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b04_09 : (List.range' (243 * 4 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b04_10 : (List.range' (243 * 4 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b04_11 : (List.range' (243 * 4 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b04_12 : (List.range' (243 * 4 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b04_13 : (List.range' (243 * 4 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b04_14 : (List.range' (243 * 4 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b04_15 : (List.range' (243 * 4 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b04_16 : (List.range' (243 * 4 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b04_17 : (List.range' (243 * 4 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b04_18 : (List.range' (243 * 4 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b04_19 : (List.range' (243 * 4 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b04_20 : (List.range' (243 * 4 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b04_21 : (List.range' (243 * 4 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b04_22 : (List.range' (243 * 4 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b04_23 : (List.range' (243 * 4 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b04_24 : (List.range' (243 * 4 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b04_25 : (List.range' (243 * 4 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b04_26 : (List.range' (243 * 4 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk04 : (List.range' (243 * 4) 243).all fB = true :=
  all_blocks (243 * 4) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b04_00
    | 1, _ => b04_01
    | 2, _ => b04_02
    | 3, _ => b04_03
    | 4, _ => b04_04
    | 5, _ => b04_05
    | 6, _ => b04_06
    | 7, _ => b04_07
    | 8, _ => b04_08
    | 9, _ => b04_09
    | 10, _ => b04_10
    | 11, _ => b04_11
    | 12, _ => b04_12
    | 13, _ => b04_13
    | 14, _ => b04_14
    | 15, _ => b04_15
    | 16, _ => b04_16
    | 17, _ => b04_17
    | 18, _ => b04_18
    | 19, _ => b04_19
    | 20, _ => b04_20
    | 21, _ => b04_21
    | 22, _ => b04_22
    | 23, _ => b04_23
    | 24, _ => b04_24
    | 25, _ => b04_25
    | 26, _ => b04_26
    | n + 27, h => absurd h (by omega)

end Field8904
