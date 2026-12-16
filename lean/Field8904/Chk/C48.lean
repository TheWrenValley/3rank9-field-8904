import Field8904.Cert

/-! Block 48 of 81: entries `243·48` to `243·48 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b48_00 : (List.range' (243 * 48 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b48_01 : (List.range' (243 * 48 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b48_02 : (List.range' (243 * 48 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b48_03 : (List.range' (243 * 48 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b48_04 : (List.range' (243 * 48 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b48_05 : (List.range' (243 * 48 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b48_06 : (List.range' (243 * 48 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b48_07 : (List.range' (243 * 48 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b48_08 : (List.range' (243 * 48 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b48_09 : (List.range' (243 * 48 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b48_10 : (List.range' (243 * 48 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b48_11 : (List.range' (243 * 48 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b48_12 : (List.range' (243 * 48 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b48_13 : (List.range' (243 * 48 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b48_14 : (List.range' (243 * 48 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b48_15 : (List.range' (243 * 48 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b48_16 : (List.range' (243 * 48 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b48_17 : (List.range' (243 * 48 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b48_18 : (List.range' (243 * 48 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b48_19 : (List.range' (243 * 48 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b48_20 : (List.range' (243 * 48 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b48_21 : (List.range' (243 * 48 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b48_22 : (List.range' (243 * 48 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b48_23 : (List.range' (243 * 48 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b48_24 : (List.range' (243 * 48 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b48_25 : (List.range' (243 * 48 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b48_26 : (List.range' (243 * 48 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk48 : (List.range' (243 * 48) 243).all fB = true :=
  all_blocks (243 * 48) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b48_00
    | 1, _ => b48_01
    | 2, _ => b48_02
    | 3, _ => b48_03
    | 4, _ => b48_04
    | 5, _ => b48_05
    | 6, _ => b48_06
    | 7, _ => b48_07
    | 8, _ => b48_08
    | 9, _ => b48_09
    | 10, _ => b48_10
    | 11, _ => b48_11
    | 12, _ => b48_12
    | 13, _ => b48_13
    | 14, _ => b48_14
    | 15, _ => b48_15
    | 16, _ => b48_16
    | 17, _ => b48_17
    | 18, _ => b48_18
    | 19, _ => b48_19
    | 20, _ => b48_20
    | 21, _ => b48_21
    | 22, _ => b48_22
    | 23, _ => b48_23
    | 24, _ => b48_24
    | 25, _ => b48_25
    | 26, _ => b48_26
    | n + 27, h => absurd h (by omega)

end Field8904
