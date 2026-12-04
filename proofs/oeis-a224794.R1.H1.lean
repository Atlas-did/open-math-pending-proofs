import OMAReductions.R_oeis_a224794_R1
import Mathlib

/-! A224794: odd non-cubes m <= 300 are 2p - q^3 with p, q prime. -/

theorem OMA.solution : OMA.R_oeis_a224794_R1.H1 := by
  unfold OMA.R_oeis_a224794_R1.H1
  intro m hm300
  interval_cases m
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact absurd ⟨1, by norm_num⟩ hnc
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨173, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨2459, 17, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨67, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨19, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨113497, 61, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨179, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨71, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨73, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨677, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25339, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact absurd ⟨3, by norm_num⟩ hnc
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨74453, 53, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1117, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨191, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨193, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25349, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨37, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1123, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨197, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨89, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3594557, 193, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨43, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1129, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3461, 19, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨12227, 29, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨97, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨701, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨647551, 109, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3467, 19, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨101, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨103, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1124087, 131, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨647557, 109, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨709, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨109, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨113539, 61, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6133, 23, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨223, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1151, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨67, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1153, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨227, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨12251, 29, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨12253, 29, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨194569, 73, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨233, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact absurd ⟨5, by norm_num⟩ hnc
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨18132409, 331, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨127, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨79, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨113557, 61, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨239, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨131, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨74509, 53, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨102761, 59, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1171, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨739, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨137, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨139, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨743, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨647593, 109, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨251, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨515231, 101, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3511, 19, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1181, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨97, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25411, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨257, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨149, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨151, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨103, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨456427, 97, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨263, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨2549, 17, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨109, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25423, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨269, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨721547, 113, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨179057, 71, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1201, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨769, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨167, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨277, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨12301, 29, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨773, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6998869, 241, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨281, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨173, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨283, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25439, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨127, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1213, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6199, 23, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨179, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨181, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6203, 23, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25447, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨293, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨2579, 17, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1223, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25453, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3557, 19, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨191, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨3559, 19, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨193, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨797, 11, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1231, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6217, 23, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨197, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨199, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨1237, 13, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨311, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨6324809, 233, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨313, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25469, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨25471, 37, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨317, 7, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨34607, 41, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨39901, 43, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨211, 5, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
  · intro hodd hnc; exact ⟨163, 3, by norm_num, by norm_num, by norm_num⟩
  · intro hodd hnc; obtain ⟨k, hk⟩ := hodd; omega
