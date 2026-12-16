import Field8904.Cert

/-! Block 35 of 81: entries `243·35` to `243·35 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b35_00 : (List.range' (243 * 35 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b35_01 : (List.range' (243 * 35 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b35_02 : (List.range' (243 * 35 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b35_03 : (List.range' (243 * 35 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b35_04 : (List.range' (243 * 35 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b35_05 : (List.range' (243 * 35 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b35_06 : (List.range' (243 * 35 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b35_07 : (List.range' (243 * 35 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b35_08 : (List.range' (243 * 35 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b35_09 : (List.range' (243 * 35 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b35_10 : (List.range' (243 * 35 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b35_11 : (List.range' (243 * 35 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b35_12 : (List.range' (243 * 35 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b35_13 : (List.range' (243 * 35 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b35_14 : (List.range' (243 * 35 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b35_15 : (List.range' (243 * 35 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b35_16 : (List.range' (243 * 35 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b35_17 : (List.range' (243 * 35 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b35_18 : (List.range' (243 * 35 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b35_19 : (List.range' (243 * 35 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b35_20 : (List.range' (243 * 35 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b35_21 : (List.range' (243 * 35 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b35_22 : (List.range' (243 * 35 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b35_23 : (List.range' (243 * 35 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b35_24 : (List.range' (243 * 35 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b35_25 : (List.range' (243 * 35 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b35_26 : (List.range' (243 * 35 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk35 : (List.range' (243 * 35) 243).all fB = true :=
  all_blocks (243 * 35) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b35_00
    | 1, _ => b35_01
    | 2, _ => b35_02
    | 3, _ => b35_03
    | 4, _ => b35_04
    | 5, _ => b35_05
    | 6, _ => b35_06
    | 7, _ => b35_07
    | 8, _ => b35_08
    | 9, _ => b35_09
    | 10, _ => b35_10
    | 11, _ => b35_11
    | 12, _ => b35_12
    | 13, _ => b35_13
    | 14, _ => b35_14
    | 15, _ => b35_15
    | 16, _ => b35_16
    | 17, _ => b35_17
    | 18, _ => b35_18
    | 19, _ => b35_19
    | 20, _ => b35_20
    | 21, _ => b35_21
    | 22, _ => b35_22
    | 23, _ => b35_23
    | 24, _ => b35_24
    | 25, _ => b35_25
    | 26, _ => b35_26
    | n + 27, h => absurd h (by omega)

end Field8904
