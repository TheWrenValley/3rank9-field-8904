import Field8904.Cert

/-! Block 69 of 81: entries `243·69` to `243·69 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b69_00 : (List.range' (243 * 69 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b69_01 : (List.range' (243 * 69 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b69_02 : (List.range' (243 * 69 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b69_03 : (List.range' (243 * 69 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b69_04 : (List.range' (243 * 69 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b69_05 : (List.range' (243 * 69 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b69_06 : (List.range' (243 * 69 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b69_07 : (List.range' (243 * 69 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b69_08 : (List.range' (243 * 69 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b69_09 : (List.range' (243 * 69 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b69_10 : (List.range' (243 * 69 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b69_11 : (List.range' (243 * 69 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b69_12 : (List.range' (243 * 69 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b69_13 : (List.range' (243 * 69 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b69_14 : (List.range' (243 * 69 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b69_15 : (List.range' (243 * 69 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b69_16 : (List.range' (243 * 69 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b69_17 : (List.range' (243 * 69 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b69_18 : (List.range' (243 * 69 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b69_19 : (List.range' (243 * 69 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b69_20 : (List.range' (243 * 69 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b69_21 : (List.range' (243 * 69 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b69_22 : (List.range' (243 * 69 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b69_23 : (List.range' (243 * 69 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b69_24 : (List.range' (243 * 69 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b69_25 : (List.range' (243 * 69 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b69_26 : (List.range' (243 * 69 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk69 : (List.range' (243 * 69) 243).all fB = true :=
  all_blocks (243 * 69) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b69_00
    | 1, _ => b69_01
    | 2, _ => b69_02
    | 3, _ => b69_03
    | 4, _ => b69_04
    | 5, _ => b69_05
    | 6, _ => b69_06
    | 7, _ => b69_07
    | 8, _ => b69_08
    | 9, _ => b69_09
    | 10, _ => b69_10
    | 11, _ => b69_11
    | 12, _ => b69_12
    | 13, _ => b69_13
    | 14, _ => b69_14
    | 15, _ => b69_15
    | 16, _ => b69_16
    | 17, _ => b69_17
    | 18, _ => b69_18
    | 19, _ => b69_19
    | 20, _ => b69_20
    | 21, _ => b69_21
    | 22, _ => b69_22
    | 23, _ => b69_23
    | 24, _ => b69_24
    | 25, _ => b69_25
    | 26, _ => b69_26
    | n + 27, h => absurd h (by omega)

end Field8904
