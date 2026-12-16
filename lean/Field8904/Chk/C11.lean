import Field8904.Cert

/-! Block 11 of 81: entries `243·11` to `243·11 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b11_00 : (List.range' (243 * 11 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b11_01 : (List.range' (243 * 11 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b11_02 : (List.range' (243 * 11 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b11_03 : (List.range' (243 * 11 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b11_04 : (List.range' (243 * 11 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b11_05 : (List.range' (243 * 11 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b11_06 : (List.range' (243 * 11 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b11_07 : (List.range' (243 * 11 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b11_08 : (List.range' (243 * 11 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b11_09 : (List.range' (243 * 11 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b11_10 : (List.range' (243 * 11 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b11_11 : (List.range' (243 * 11 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b11_12 : (List.range' (243 * 11 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b11_13 : (List.range' (243 * 11 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b11_14 : (List.range' (243 * 11 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b11_15 : (List.range' (243 * 11 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b11_16 : (List.range' (243 * 11 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b11_17 : (List.range' (243 * 11 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b11_18 : (List.range' (243 * 11 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b11_19 : (List.range' (243 * 11 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b11_20 : (List.range' (243 * 11 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b11_21 : (List.range' (243 * 11 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b11_22 : (List.range' (243 * 11 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b11_23 : (List.range' (243 * 11 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b11_24 : (List.range' (243 * 11 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b11_25 : (List.range' (243 * 11 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b11_26 : (List.range' (243 * 11 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk11 : (List.range' (243 * 11) 243).all fB = true :=
  all_blocks (243 * 11) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b11_00
    | 1, _ => b11_01
    | 2, _ => b11_02
    | 3, _ => b11_03
    | 4, _ => b11_04
    | 5, _ => b11_05
    | 6, _ => b11_06
    | 7, _ => b11_07
    | 8, _ => b11_08
    | 9, _ => b11_09
    | 10, _ => b11_10
    | 11, _ => b11_11
    | 12, _ => b11_12
    | 13, _ => b11_13
    | 14, _ => b11_14
    | 15, _ => b11_15
    | 16, _ => b11_16
    | 17, _ => b11_17
    | 18, _ => b11_18
    | 19, _ => b11_19
    | 20, _ => b11_20
    | 21, _ => b11_21
    | 22, _ => b11_22
    | 23, _ => b11_23
    | 24, _ => b11_24
    | 25, _ => b11_25
    | 26, _ => b11_26
    | n + 27, h => absurd h (by omega)

end Field8904
