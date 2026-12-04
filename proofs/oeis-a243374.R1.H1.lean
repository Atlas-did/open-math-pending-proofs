import OMAReductions.R_oeis_a243374_R1
import Mathlib

/-! A243374: n ending in 1,3,7,9 has an explicit k with both concatenations prime. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := by
  unfold OMA.R_oeis_a243374_R1.H1
  intro n hn200 hpos hadm
  interval_cases n
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 1 1 = 11 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 1 = 11 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 3 1 = 31 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 3 = 13 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 7 1 = 71 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 7 = 17 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 9 7 = 97 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 9 = 79 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 11 3 = 113 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 11 = 311 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 13 1 = 131 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 13 = 113 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 17 3 = 173 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 17 = 317 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 19 7 = 197 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 19 = 719 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 21 13 = 2113 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 13 21 = 1321 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨11, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 23 11 = 2311 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 11 23 = 1123 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 27 1 = 271 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 27 = 127 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨27, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 29 27 = 2927 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 27 29 = 2729 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 31 1 = 311 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 31 = 131 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 33 7 = 337 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 33 = 733 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 37 3 = 373 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 37 = 337 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 39 7 = 397 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 39 = 739 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 41 9 = 419 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 41 = 941 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨39, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 43 39 = 4339 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 39 43 = 3943 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 47 9 = 479 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 47 = 947 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 49 1 = 491 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 49 = 149 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨19, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 51 19 = 5119 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 19 51 = 1951 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨51, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 53 51 = 5351 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 51 53 = 5153 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 57 1 = 571 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 57 = 157 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 59 3 = 593 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 59 = 359 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 61 7 = 617 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 61 = 761 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 63 1 = 631 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 63 = 163 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 67 3 = 673 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 67 = 367 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨49, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 69 49 = 6949 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 49 69 = 4969 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 71 9 = 719 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 71 = 971 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 73 3 = 733 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 73 = 373 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨17, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 77 17 = 7717 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 17 77 = 1777 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨19, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 79 19 = 7919 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 19 79 = 1979 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 81 1 = 811 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 81 = 181 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 83 9 = 839 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 83 = 983 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 87 7 = 877 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 87 = 787 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨23, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 89 23 = 8923 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 23 89 = 2389 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 91 1 = 911 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 91 = 191 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨11, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 93 11 = 9311 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 11 93 = 1193 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 97 1 = 971 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 97 = 197 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 99 1 = 991 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 99 = 199 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨77, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 101 77 = 10177 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 77 101 = 77101 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 103 1 = 1031 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 103 = 1103 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨33, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 107 33 = 10733 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 33 107 = 33107 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 109 1 = 1091 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 109 = 1109 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨109, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 111 109 = 111109 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 109 111 = 109111 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨11, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 113 11 = 11311 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 11 113 = 11113 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 117 1 = 1171 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 117 = 1117 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 119 3 = 1193 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 119 = 3119 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 121 3 = 1213 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 121 = 3121 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 123 1 = 1231 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 123 = 1123 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 127 7 = 1277 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 127 = 7127 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 129 1 = 1291 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 129 = 1129 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨51, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 131 51 = 13151 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 51 131 = 51131 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨39, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 133 39 = 13339 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 39 133 = 39133 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 137 3 = 1373 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 137 = 3137 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨21, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 139 21 = 13921 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 21 139 = 21139 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨59, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 141 59 = 14159 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 59 141 = 59141 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨21, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 143 21 = 14321 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 21 143 = 21143 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 147 13 = 14713 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 13 147 = 13147 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨47, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 149 47 = 14947 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 47 149 = 47149 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 151 1 = 1511 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 151 = 1151 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 153 1 = 1531 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 153 = 1153 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 157 9 = 1579 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 157 = 9157 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 159 7 = 1597 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 159 = 7159 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 161 9 = 1619 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 161 = 9161 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨19, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 163 19 = 16319 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 19 163 = 19163 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨29, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 167 29 = 16729 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 29 167 = 29167 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 169 3 = 1693 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 169 = 3169 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨37, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 171 37 = 17137 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 37 171 = 37171 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨149, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 173 149 = 173149 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 149 173 = 149173 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨7, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 177 7 = 1777 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 7 177 = 7177 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨21, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 179 21 = 17921 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 21 179 = 21179 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 181 1 = 1811 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 181 = 1181 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨13, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 183 13 = 18313 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 13 183 = 13183 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 187 1 = 1871 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 187 = 1187 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨17, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 189 17 = 18917 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 17 189 = 17189 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨3, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 191 3 = 1913 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 3 191 = 3191 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨1, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 193 1 = 1931 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 1 193 = 1193 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · exfalso; norm_num at hadm
  · refine ⟨27, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 197 27 = 19727 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 27 197 = 27197 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
  · refine ⟨9, by norm_num, ?_, ?_⟩
    · have h : OMA.S_oeis_a243374.cat 199 9 = 1999 := by decide
      rw [h]; norm_num
    · have h : OMA.S_oeis_a243374.cat 9 199 = 9199 := by decide
      rw [h]; norm_num
  · exfalso; norm_num at hadm
