import Field8904.Cert

/-! Block 74 of 81: entries `243·74` to `243·74 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b74_00 : (List.range' (243 * 74 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b74_01 : (List.range' (243 * 74 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b74_02 : (List.range' (243 * 74 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b74_03 : (List.range' (243 * 74 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b74_04 : (List.range' (243 * 74 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b74_05 : (List.range' (243 * 74 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b74_06 : (List.range' (243 * 74 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b74_07 : (List.range' (243 * 74 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b74_08 : (List.range' (243 * 74 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b74_09 : (List.range' (243 * 74 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b74_10 : (List.range' (243 * 74 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b74_11 : (List.range' (243 * 74 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b74_12 : (List.range' (243 * 74 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b74_13 : (List.range' (243 * 74 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b74_14 : (List.range' (243 * 74 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b74_15 : (List.range' (243 * 74 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b74_16 : (List.range' (243 * 74 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b74_17 : (List.range' (243 * 74 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b74_18 : (List.range' (243 * 74 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b74_19 : (List.range' (243 * 74 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b74_20 : (List.range' (243 * 74 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b74_21 : (List.range' (243 * 74 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b74_22 : (List.range' (243 * 74 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b74_23 : (List.range' (243 * 74 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b74_24 : (List.range' (243 * 74 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b74_25 : (List.range' (243 * 74 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b74_26 : (List.range' (243 * 74 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk74 : (List.range' (243 * 74) 243).all fB = true :=
  all_blocks (243 * 74) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b74_00
    | 1, _ => b74_01
    | 2, _ => b74_02
    | 3, _ => b74_03
    | 4, _ => b74_04
    | 5, _ => b74_05
    | 6, _ => b74_06
    | 7, _ => b74_07
    | 8, _ => b74_08
    | 9, _ => b74_09
    | 10, _ => b74_10
    | 11, _ => b74_11
    | 12, _ => b74_12
    | 13, _ => b74_13
    | 14, _ => b74_14
    | 15, _ => b74_15
    | 16, _ => b74_16
    | 17, _ => b74_17
    | 18, _ => b74_18
    | 19, _ => b74_19
    | 20, _ => b74_20
    | 21, _ => b74_21
    | 22, _ => b74_22
    | 23, _ => b74_23
    | 24, _ => b74_24
    | 25, _ => b74_25
    | 26, _ => b74_26
    | n + 27, h => absurd h (by omega)

end Field8904
