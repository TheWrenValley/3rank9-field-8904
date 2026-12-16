import Field8904.Cert

/-! Block 1 of 81: entries `243·1` to `243·1 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b01_00 : (List.range' (243 * 1 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b01_01 : (List.range' (243 * 1 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b01_02 : (List.range' (243 * 1 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b01_03 : (List.range' (243 * 1 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b01_04 : (List.range' (243 * 1 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b01_05 : (List.range' (243 * 1 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b01_06 : (List.range' (243 * 1 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b01_07 : (List.range' (243 * 1 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b01_08 : (List.range' (243 * 1 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b01_09 : (List.range' (243 * 1 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b01_10 : (List.range' (243 * 1 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b01_11 : (List.range' (243 * 1 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b01_12 : (List.range' (243 * 1 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b01_13 : (List.range' (243 * 1 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b01_14 : (List.range' (243 * 1 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b01_15 : (List.range' (243 * 1 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b01_16 : (List.range' (243 * 1 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b01_17 : (List.range' (243 * 1 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b01_18 : (List.range' (243 * 1 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b01_19 : (List.range' (243 * 1 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b01_20 : (List.range' (243 * 1 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b01_21 : (List.range' (243 * 1 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b01_22 : (List.range' (243 * 1 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b01_23 : (List.range' (243 * 1 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b01_24 : (List.range' (243 * 1 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b01_25 : (List.range' (243 * 1 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b01_26 : (List.range' (243 * 1 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk01 : (List.range' (243 * 1) 243).all fB = true :=
  all_blocks (243 * 1) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b01_00
    | 1, _ => b01_01
    | 2, _ => b01_02
    | 3, _ => b01_03
    | 4, _ => b01_04
    | 5, _ => b01_05
    | 6, _ => b01_06
    | 7, _ => b01_07
    | 8, _ => b01_08
    | 9, _ => b01_09
    | 10, _ => b01_10
    | 11, _ => b01_11
    | 12, _ => b01_12
    | 13, _ => b01_13
    | 14, _ => b01_14
    | 15, _ => b01_15
    | 16, _ => b01_16
    | 17, _ => b01_17
    | 18, _ => b01_18
    | 19, _ => b01_19
    | 20, _ => b01_20
    | 21, _ => b01_21
    | 22, _ => b01_22
    | 23, _ => b01_23
    | 24, _ => b01_24
    | 25, _ => b01_25
    | 26, _ => b01_26
    | n + 27, h => absurd h (by omega)

end Field8904
