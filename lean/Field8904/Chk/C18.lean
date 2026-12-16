import Field8904.Cert

/-! Block 18 of 81: entries `243·18` to `243·18 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b18_00 : (List.range' (243 * 18 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b18_01 : (List.range' (243 * 18 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b18_02 : (List.range' (243 * 18 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b18_03 : (List.range' (243 * 18 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b18_04 : (List.range' (243 * 18 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b18_05 : (List.range' (243 * 18 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b18_06 : (List.range' (243 * 18 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b18_07 : (List.range' (243 * 18 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b18_08 : (List.range' (243 * 18 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b18_09 : (List.range' (243 * 18 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b18_10 : (List.range' (243 * 18 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b18_11 : (List.range' (243 * 18 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b18_12 : (List.range' (243 * 18 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b18_13 : (List.range' (243 * 18 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b18_14 : (List.range' (243 * 18 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b18_15 : (List.range' (243 * 18 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b18_16 : (List.range' (243 * 18 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b18_17 : (List.range' (243 * 18 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b18_18 : (List.range' (243 * 18 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b18_19 : (List.range' (243 * 18 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b18_20 : (List.range' (243 * 18 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b18_21 : (List.range' (243 * 18 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b18_22 : (List.range' (243 * 18 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b18_23 : (List.range' (243 * 18 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b18_24 : (List.range' (243 * 18 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b18_25 : (List.range' (243 * 18 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b18_26 : (List.range' (243 * 18 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk18 : (List.range' (243 * 18) 243).all fB = true :=
  all_blocks (243 * 18) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b18_00
    | 1, _ => b18_01
    | 2, _ => b18_02
    | 3, _ => b18_03
    | 4, _ => b18_04
    | 5, _ => b18_05
    | 6, _ => b18_06
    | 7, _ => b18_07
    | 8, _ => b18_08
    | 9, _ => b18_09
    | 10, _ => b18_10
    | 11, _ => b18_11
    | 12, _ => b18_12
    | 13, _ => b18_13
    | 14, _ => b18_14
    | 15, _ => b18_15
    | 16, _ => b18_16
    | 17, _ => b18_17
    | 18, _ => b18_18
    | 19, _ => b18_19
    | 20, _ => b18_20
    | 21, _ => b18_21
    | 22, _ => b18_22
    | 23, _ => b18_23
    | 24, _ => b18_24
    | 25, _ => b18_25
    | 26, _ => b18_26
    | n + 27, h => absurd h (by omega)

end Field8904
