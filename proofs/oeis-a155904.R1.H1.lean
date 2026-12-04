import OMAReductions.R_oeis_a155904_R1
import Mathlib

/-! A155904: odd m with 15 <= m <= 500 is p + 2^x + 5*2^y with p an odd prime. -/

theorem OMA.solution : OMA.R_oeis_a155904_R1.H1 := by
  unfold OMA.R_oeis_a155904_R1.H1
  intro m hm500 hm15 hmOdd
  have h15 : 15 ≤ m := hm15
  interval_cases m
  · exact ⟨3, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨7, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨7, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨11, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨13, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨17, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨19, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨11, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨23, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨23, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨17, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨29, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨31, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨23, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨37, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨29, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨41, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨43, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨43, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨47, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨19, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨41, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨53, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨53, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨47, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨59, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨61, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨53, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨53, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨67, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨59, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨71, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨73, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨67, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨79, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨71, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨83, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨83, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨17, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨89, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨61, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨83, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨83, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨97, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨89, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨101, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨103, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨103, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨107, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨109, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨101, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨107, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨109, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨109, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨127, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨59, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨131, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨103, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨103, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨137, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨139, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨131, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨137, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨149, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨151, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨83, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨157, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨149, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨151, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨163, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨167, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨139, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨101, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨167, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨179, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨181, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨157, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨179, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨191, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨193, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨197, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨199, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨191, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨193, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨193, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨197, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨199, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨211, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨211, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨199, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨67, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨149, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨211, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨223, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨223, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨227, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨229, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨229, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨233, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨233, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨227, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨239, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨241, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨233, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨233, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨97, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨239, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨251, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨223, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨223, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨257, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨229, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨251, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨257, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨269, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨271, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨269, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨281, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨283, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨277, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨139, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨281, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨293, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨293, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨227, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨269, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨271, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨293, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨293, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨307, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨239, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨311, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨313, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨5, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨317, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨317, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨311, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨313, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨313, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨317, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨179, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨331, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨263, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨337, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨269, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨331, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨313, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨313, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨347, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨349, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨281, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨347, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨359, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨331, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨367, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨359, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨61, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨373, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨373, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨367, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨379, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨311, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨317, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨389, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨241, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨397, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨389, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨401, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨373, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨373, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨397, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨409, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨401, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨383, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨347, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨419, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨421, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨353, 2, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨397, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨419, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨431, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨433, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨433, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨367, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨439, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨431, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨443, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨443, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨137, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨449, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨421, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨443, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨443, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨457, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨449, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨461, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨463, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨463, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨467, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨439, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨461, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨463, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨463, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨467, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨479, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨331, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨173, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
  · exact ⟨487, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; obtain ⟨k, hk⟩ := hmOdd; omega
