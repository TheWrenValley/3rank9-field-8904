import Field8904.Cert

/-! Block 76 of 81: entries `243·76` to `243·76 + 242`, in 27 kernel-checked pieces of 9. -/

namespace Field8904

set_option maxRecDepth 100000

theorem b76_00 : (List.range' (243 * 76 + 9 * 0) 9).all fB = true := by decide +kernel
theorem b76_01 : (List.range' (243 * 76 + 9 * 1) 9).all fB = true := by decide +kernel
theorem b76_02 : (List.range' (243 * 76 + 9 * 2) 9).all fB = true := by decide +kernel
theorem b76_03 : (List.range' (243 * 76 + 9 * 3) 9).all fB = true := by decide +kernel
theorem b76_04 : (List.range' (243 * 76 + 9 * 4) 9).all fB = true := by decide +kernel
theorem b76_05 : (List.range' (243 * 76 + 9 * 5) 9).all fB = true := by decide +kernel
theorem b76_06 : (List.range' (243 * 76 + 9 * 6) 9).all fB = true := by decide +kernel
theorem b76_07 : (List.range' (243 * 76 + 9 * 7) 9).all fB = true := by decide +kernel
theorem b76_08 : (List.range' (243 * 76 + 9 * 8) 9).all fB = true := by decide +kernel
theorem b76_09 : (List.range' (243 * 76 + 9 * 9) 9).all fB = true := by decide +kernel
theorem b76_10 : (List.range' (243 * 76 + 9 * 10) 9).all fB = true := by decide +kernel
theorem b76_11 : (List.range' (243 * 76 + 9 * 11) 9).all fB = true := by decide +kernel
theorem b76_12 : (List.range' (243 * 76 + 9 * 12) 9).all fB = true := by decide +kernel
theorem b76_13 : (List.range' (243 * 76 + 9 * 13) 9).all fB = true := by decide +kernel
theorem b76_14 : (List.range' (243 * 76 + 9 * 14) 9).all fB = true := by decide +kernel
theorem b76_15 : (List.range' (243 * 76 + 9 * 15) 9).all fB = true := by decide +kernel
theorem b76_16 : (List.range' (243 * 76 + 9 * 16) 9).all fB = true := by decide +kernel
theorem b76_17 : (List.range' (243 * 76 + 9 * 17) 9).all fB = true := by decide +kernel
theorem b76_18 : (List.range' (243 * 76 + 9 * 18) 9).all fB = true := by decide +kernel
theorem b76_19 : (List.range' (243 * 76 + 9 * 19) 9).all fB = true := by decide +kernel
theorem b76_20 : (List.range' (243 * 76 + 9 * 20) 9).all fB = true := by decide +kernel
theorem b76_21 : (List.range' (243 * 76 + 9 * 21) 9).all fB = true := by decide +kernel
theorem b76_22 : (List.range' (243 * 76 + 9 * 22) 9).all fB = true := by decide +kernel
theorem b76_23 : (List.range' (243 * 76 + 9 * 23) 9).all fB = true := by decide +kernel
theorem b76_24 : (List.range' (243 * 76 + 9 * 24) 9).all fB = true := by decide +kernel
theorem b76_25 : (List.range' (243 * 76 + 9 * 25) 9).all fB = true := by decide +kernel
theorem b76_26 : (List.range' (243 * 76 + 9 * 26) 9).all fB = true := by decide +kernel

theorem chk76 : (List.range' (243 * 76) 243).all fB = true :=
  all_blocks (243 * 76) 9 27 fun j hj =>
    match j, hj with
    | 0, _ => b76_00
    | 1, _ => b76_01
    | 2, _ => b76_02
    | 3, _ => b76_03
    | 4, _ => b76_04
    | 5, _ => b76_05
    | 6, _ => b76_06
    | 7, _ => b76_07
    | 8, _ => b76_08
    | 9, _ => b76_09
    | 10, _ => b76_10
    | 11, _ => b76_11
    | 12, _ => b76_12
    | 13, _ => b76_13
    | 14, _ => b76_14
    | 15, _ => b76_15
    | 16, _ => b76_16
    | 17, _ => b76_17
    | 18, _ => b76_18
    | 19, _ => b76_19
    | 20, _ => b76_20
    | 21, _ => b76_21
    | 22, _ => b76_22
    | 23, _ => b76_23
    | 24, _ => b76_24
    | 25, _ => b76_25
    | 26, _ => b76_26
    | n + 27, h => absurd h (by omega)

end Field8904
