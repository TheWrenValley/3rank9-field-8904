import Field8904.Chk.C00
import Field8904.Chk.C01
import Field8904.Chk.C02
import Field8904.Chk.C03
import Field8904.Chk.C04
import Field8904.Chk.C05
import Field8904.Chk.C06
import Field8904.Chk.C07
import Field8904.Chk.C08
import Field8904.Chk.C09
import Field8904.Chk.C10
import Field8904.Chk.C11
import Field8904.Chk.C12
import Field8904.Chk.C13
import Field8904.Chk.C14
import Field8904.Chk.C15
import Field8904.Chk.C16
import Field8904.Chk.C17
import Field8904.Chk.C18
import Field8904.Chk.C19
import Field8904.Chk.C20
import Field8904.Chk.C21
import Field8904.Chk.C22
import Field8904.Chk.C23
import Field8904.Chk.C24
import Field8904.Chk.C25
import Field8904.Chk.C26
import Field8904.Chk.C27
import Field8904.Chk.C28
import Field8904.Chk.C29
import Field8904.Chk.C30
import Field8904.Chk.C31
import Field8904.Chk.C32
import Field8904.Chk.C33
import Field8904.Chk.C34
import Field8904.Chk.C35
import Field8904.Chk.C36
import Field8904.Chk.C37
import Field8904.Chk.C38
import Field8904.Chk.C39
import Field8904.Chk.C40
import Field8904.Chk.C41
import Field8904.Chk.C42
import Field8904.Chk.C43
import Field8904.Chk.C44
import Field8904.Chk.C45
import Field8904.Chk.C46
import Field8904.Chk.C47
import Field8904.Chk.C48
import Field8904.Chk.C49
import Field8904.Chk.C50
import Field8904.Chk.C51
import Field8904.Chk.C52
import Field8904.Chk.C53
import Field8904.Chk.C54
import Field8904.Chk.C55
import Field8904.Chk.C56
import Field8904.Chk.C57
import Field8904.Chk.C58
import Field8904.Chk.C59
import Field8904.Chk.C60
import Field8904.Chk.C61
import Field8904.Chk.C62
import Field8904.Chk.C63
import Field8904.Chk.C64
import Field8904.Chk.C65
import Field8904.Chk.C66
import Field8904.Chk.C67
import Field8904.Chk.C68
import Field8904.Chk.C69
import Field8904.Chk.C70
import Field8904.Chk.C71
import Field8904.Chk.C72
import Field8904.Chk.C73
import Field8904.Chk.C74
import Field8904.Chk.C75
import Field8904.Chk.C76
import Field8904.Chk.C77
import Field8904.Chk.C78
import Field8904.Chk.C79
import Field8904.Chk.C80

/-! # The 19,683 per-entry checks, in 81 kernel-checked blocks of 243 -/

namespace Field8904

theorem chk_block : ∀ i < 81, (List.range' (243 * i) 243).all fB = true := fun i hi =>
  match i, hi with
  | 0, _ => chk00
  | 1, _ => chk01
  | 2, _ => chk02
  | 3, _ => chk03
  | 4, _ => chk04
  | 5, _ => chk05
  | 6, _ => chk06
  | 7, _ => chk07
  | 8, _ => chk08
  | 9, _ => chk09
  | 10, _ => chk10
  | 11, _ => chk11
  | 12, _ => chk12
  | 13, _ => chk13
  | 14, _ => chk14
  | 15, _ => chk15
  | 16, _ => chk16
  | 17, _ => chk17
  | 18, _ => chk18
  | 19, _ => chk19
  | 20, _ => chk20
  | 21, _ => chk21
  | 22, _ => chk22
  | 23, _ => chk23
  | 24, _ => chk24
  | 25, _ => chk25
  | 26, _ => chk26
  | 27, _ => chk27
  | 28, _ => chk28
  | 29, _ => chk29
  | 30, _ => chk30
  | 31, _ => chk31
  | 32, _ => chk32
  | 33, _ => chk33
  | 34, _ => chk34
  | 35, _ => chk35
  | 36, _ => chk36
  | 37, _ => chk37
  | 38, _ => chk38
  | 39, _ => chk39
  | 40, _ => chk40
  | 41, _ => chk41
  | 42, _ => chk42
  | 43, _ => chk43
  | 44, _ => chk44
  | 45, _ => chk45
  | 46, _ => chk46
  | 47, _ => chk47
  | 48, _ => chk48
  | 49, _ => chk49
  | 50, _ => chk50
  | 51, _ => chk51
  | 52, _ => chk52
  | 53, _ => chk53
  | 54, _ => chk54
  | 55, _ => chk55
  | 56, _ => chk56
  | 57, _ => chk57
  | 58, _ => chk58
  | 59, _ => chk59
  | 60, _ => chk60
  | 61, _ => chk61
  | 62, _ => chk62
  | 63, _ => chk63
  | 64, _ => chk64
  | 65, _ => chk65
  | 66, _ => chk66
  | 67, _ => chk67
  | 68, _ => chk68
  | 69, _ => chk69
  | 70, _ => chk70
  | 71, _ => chk71
  | 72, _ => chk72
  | 73, _ => chk73
  | 74, _ => chk74
  | 75, _ => chk75
  | 76, _ => chk76
  | 77, _ => chk77
  | 78, _ => chk78
  | 79, _ => chk79
  | 80, _ => chk80
  | n + 81, h => absurd h (by omega)

theorem range_all : (List.range N9).all fB = true := by
  rw [List.range_eq_range', show N9 = 243 * 81 by rfl]
  exact all_blocks 0 243 81 fun i hi => by simpa using chk_block i hi

end Field8904
