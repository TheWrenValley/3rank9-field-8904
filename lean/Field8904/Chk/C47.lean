import Field8904.Cert

/-! Block 47 of 81: entries `243·47` to `243·47 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b47_00 : (List.range' (243 * 47 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b47_01 : (List.range' (243 * 47 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b47_02 : (List.range' (243 * 47 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b47_03 : (List.range' (243 * 47 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b47_04 : (List.range' (243 * 47 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b47_05 : (List.range' (243 * 47 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b47_06 : (List.range' (243 * 47 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b47_07 : (List.range' (243 * 47 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b47_08 : (List.range' (243 * 47 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b47_09 : (List.range' (243 * 47 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b47_10 : (List.range' (243 * 47 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b47_11 : (List.range' (243 * 47 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b47_12 : (List.range' (243 * 47 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b47_13 : (List.range' (243 * 47 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b47_14 : (List.range' (243 * 47 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b47_15 : (List.range' (243 * 47 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b47_16 : (List.range' (243 * 47 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b47_17 : (List.range' (243 * 47 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b47_18 : (List.range' (243 * 47 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b47_19 : (List.range' (243 * 47 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b47_20 : (List.range' (243 * 47 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b47_21 : (List.range' (243 * 47 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b47_22 : (List.range' (243 * 47 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b47_23 : (List.range' (243 * 47 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b47_24 : (List.range' (243 * 47 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b47_25 : (List.range' (243 * 47 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b47_26 : (List.range' (243 * 47 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk47 : (List.range' (243 * 47) 243).all fB = true :=
  all_blocks (243 * 47) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b47_00
    | 1, _ => b47_01
    | 2, _ => b47_02
    | 3, _ => b47_03
    | 4, _ => b47_04
    | 5, _ => b47_05
    | 6, _ => b47_06
    | 7, _ => b47_07
    | 8, _ => b47_08
    | 9, _ => b47_09
    | 10, _ => b47_10
    | 11, _ => b47_11
    | 12, _ => b47_12
    | 13, _ => b47_13
    | 14, _ => b47_14
    | 15, _ => b47_15
    | 16, _ => b47_16
    | 17, _ => b47_17
    | 18, _ => b47_18
    | 19, _ => b47_19
    | 20, _ => b47_20
    | 21, _ => b47_21
    | 22, _ => b47_22
    | 23, _ => b47_23
    | 24, _ => b47_24
    | 25, _ => b47_25
    | 26, _ => b47_26
    | n + 27, h => absurd h (by omega)

end Field8904
