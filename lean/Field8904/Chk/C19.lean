import Field8904.Cert

/-! Block 19 of 81: entries `243·19` to `243·19 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b19_00 : (List.range' (243 * 19 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b19_01 : (List.range' (243 * 19 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b19_02 : (List.range' (243 * 19 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b19_03 : (List.range' (243 * 19 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b19_04 : (List.range' (243 * 19 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b19_05 : (List.range' (243 * 19 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b19_06 : (List.range' (243 * 19 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b19_07 : (List.range' (243 * 19 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b19_08 : (List.range' (243 * 19 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b19_09 : (List.range' (243 * 19 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b19_10 : (List.range' (243 * 19 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b19_11 : (List.range' (243 * 19 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b19_12 : (List.range' (243 * 19 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b19_13 : (List.range' (243 * 19 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b19_14 : (List.range' (243 * 19 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b19_15 : (List.range' (243 * 19 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b19_16 : (List.range' (243 * 19 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b19_17 : (List.range' (243 * 19 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b19_18 : (List.range' (243 * 19 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b19_19 : (List.range' (243 * 19 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b19_20 : (List.range' (243 * 19 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b19_21 : (List.range' (243 * 19 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b19_22 : (List.range' (243 * 19 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b19_23 : (List.range' (243 * 19 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b19_24 : (List.range' (243 * 19 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b19_25 : (List.range' (243 * 19 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b19_26 : (List.range' (243 * 19 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk19 : (List.range' (243 * 19) 243).all fB = true :=
  all_blocks (243 * 19) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b19_00
    | 1, _ => b19_01
    | 2, _ => b19_02
    | 3, _ => b19_03
    | 4, _ => b19_04
    | 5, _ => b19_05
    | 6, _ => b19_06
    | 7, _ => b19_07
    | 8, _ => b19_08
    | 9, _ => b19_09
    | 10, _ => b19_10
    | 11, _ => b19_11
    | 12, _ => b19_12
    | 13, _ => b19_13
    | 14, _ => b19_14
    | 15, _ => b19_15
    | 16, _ => b19_16
    | 17, _ => b19_17
    | 18, _ => b19_18
    | 19, _ => b19_19
    | 20, _ => b19_20
    | 21, _ => b19_21
    | 22, _ => b19_22
    | 23, _ => b19_23
    | 24, _ => b19_24
    | 25, _ => b19_25
    | 26, _ => b19_26
    | n + 27, h => absurd h (by omega)

end Field8904
