import Field8904.Cert

/-! Block 8 of 81: entries `243·8` to `243·8 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b08_00 : (List.range' (243 * 8 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b08_01 : (List.range' (243 * 8 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b08_02 : (List.range' (243 * 8 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b08_03 : (List.range' (243 * 8 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b08_04 : (List.range' (243 * 8 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b08_05 : (List.range' (243 * 8 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b08_06 : (List.range' (243 * 8 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b08_07 : (List.range' (243 * 8 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b08_08 : (List.range' (243 * 8 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b08_09 : (List.range' (243 * 8 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b08_10 : (List.range' (243 * 8 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b08_11 : (List.range' (243 * 8 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b08_12 : (List.range' (243 * 8 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b08_13 : (List.range' (243 * 8 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b08_14 : (List.range' (243 * 8 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b08_15 : (List.range' (243 * 8 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b08_16 : (List.range' (243 * 8 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b08_17 : (List.range' (243 * 8 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b08_18 : (List.range' (243 * 8 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b08_19 : (List.range' (243 * 8 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b08_20 : (List.range' (243 * 8 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b08_21 : (List.range' (243 * 8 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b08_22 : (List.range' (243 * 8 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b08_23 : (List.range' (243 * 8 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b08_24 : (List.range' (243 * 8 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b08_25 : (List.range' (243 * 8 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b08_26 : (List.range' (243 * 8 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk08 : (List.range' (243 * 8) 243).all fB = true :=
  all_blocks (243 * 8) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b08_00
    | 1, _ => b08_01
    | 2, _ => b08_02
    | 3, _ => b08_03
    | 4, _ => b08_04
    | 5, _ => b08_05
    | 6, _ => b08_06
    | 7, _ => b08_07
    | 8, _ => b08_08
    | 9, _ => b08_09
    | 10, _ => b08_10
    | 11, _ => b08_11
    | 12, _ => b08_12
    | 13, _ => b08_13
    | 14, _ => b08_14
    | 15, _ => b08_15
    | 16, _ => b08_16
    | 17, _ => b08_17
    | 18, _ => b08_18
    | 19, _ => b08_19
    | 20, _ => b08_20
    | 21, _ => b08_21
    | 22, _ => b08_22
    | 23, _ => b08_23
    | 24, _ => b08_24
    | 25, _ => b08_25
    | 26, _ => b08_26
    | n + 27, h => absurd h (by omega)

end Field8904
