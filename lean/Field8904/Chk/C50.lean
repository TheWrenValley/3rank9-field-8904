import Field8904.Cert

/-! Block 50 of 81: entries `243·50` to `243·50 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b50_00 : (List.range' (243 * 50 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b50_01 : (List.range' (243 * 50 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b50_02 : (List.range' (243 * 50 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b50_03 : (List.range' (243 * 50 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b50_04 : (List.range' (243 * 50 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b50_05 : (List.range' (243 * 50 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b50_06 : (List.range' (243 * 50 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b50_07 : (List.range' (243 * 50 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b50_08 : (List.range' (243 * 50 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b50_09 : (List.range' (243 * 50 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b50_10 : (List.range' (243 * 50 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b50_11 : (List.range' (243 * 50 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b50_12 : (List.range' (243 * 50 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b50_13 : (List.range' (243 * 50 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b50_14 : (List.range' (243 * 50 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b50_15 : (List.range' (243 * 50 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b50_16 : (List.range' (243 * 50 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b50_17 : (List.range' (243 * 50 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b50_18 : (List.range' (243 * 50 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b50_19 : (List.range' (243 * 50 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b50_20 : (List.range' (243 * 50 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b50_21 : (List.range' (243 * 50 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b50_22 : (List.range' (243 * 50 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b50_23 : (List.range' (243 * 50 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b50_24 : (List.range' (243 * 50 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b50_25 : (List.range' (243 * 50 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b50_26 : (List.range' (243 * 50 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk50 : (List.range' (243 * 50) 243).all fB = true :=
  all_blocks (243 * 50) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b50_00
    | 1, _ => b50_01
    | 2, _ => b50_02
    | 3, _ => b50_03
    | 4, _ => b50_04
    | 5, _ => b50_05
    | 6, _ => b50_06
    | 7, _ => b50_07
    | 8, _ => b50_08
    | 9, _ => b50_09
    | 10, _ => b50_10
    | 11, _ => b50_11
    | 12, _ => b50_12
    | 13, _ => b50_13
    | 14, _ => b50_14
    | 15, _ => b50_15
    | 16, _ => b50_16
    | 17, _ => b50_17
    | 18, _ => b50_18
    | 19, _ => b50_19
    | 20, _ => b50_20
    | 21, _ => b50_21
    | 22, _ => b50_22
    | 23, _ => b50_23
    | 24, _ => b50_24
    | 25, _ => b50_25
    | 26, _ => b50_26
    | n + 27, h => absurd h (by omega)

end Field8904
