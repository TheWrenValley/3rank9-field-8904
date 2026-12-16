import Field8904.Cert

/-! Block 63 of 81: entries `243·63` to `243·63 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b63_00 : (List.range' (243 * 63 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b63_01 : (List.range' (243 * 63 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b63_02 : (List.range' (243 * 63 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b63_03 : (List.range' (243 * 63 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b63_04 : (List.range' (243 * 63 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b63_05 : (List.range' (243 * 63 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b63_06 : (List.range' (243 * 63 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b63_07 : (List.range' (243 * 63 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b63_08 : (List.range' (243 * 63 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b63_09 : (List.range' (243 * 63 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b63_10 : (List.range' (243 * 63 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b63_11 : (List.range' (243 * 63 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b63_12 : (List.range' (243 * 63 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b63_13 : (List.range' (243 * 63 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b63_14 : (List.range' (243 * 63 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b63_15 : (List.range' (243 * 63 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b63_16 : (List.range' (243 * 63 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b63_17 : (List.range' (243 * 63 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b63_18 : (List.range' (243 * 63 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b63_19 : (List.range' (243 * 63 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b63_20 : (List.range' (243 * 63 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b63_21 : (List.range' (243 * 63 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b63_22 : (List.range' (243 * 63 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b63_23 : (List.range' (243 * 63 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b63_24 : (List.range' (243 * 63 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b63_25 : (List.range' (243 * 63 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b63_26 : (List.range' (243 * 63 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk63 : (List.range' (243 * 63) 243).all fB = true :=
  all_blocks (243 * 63) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b63_00
    | 1, _ => b63_01
    | 2, _ => b63_02
    | 3, _ => b63_03
    | 4, _ => b63_04
    | 5, _ => b63_05
    | 6, _ => b63_06
    | 7, _ => b63_07
    | 8, _ => b63_08
    | 9, _ => b63_09
    | 10, _ => b63_10
    | 11, _ => b63_11
    | 12, _ => b63_12
    | 13, _ => b63_13
    | 14, _ => b63_14
    | 15, _ => b63_15
    | 16, _ => b63_16
    | 17, _ => b63_17
    | 18, _ => b63_18
    | 19, _ => b63_19
    | 20, _ => b63_20
    | 21, _ => b63_21
    | 22, _ => b63_22
    | 23, _ => b63_23
    | 24, _ => b63_24
    | 25, _ => b63_25
    | 26, _ => b63_26
    | n + 27, h => absurd h (by omega)

end Field8904
