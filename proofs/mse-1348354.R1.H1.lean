import OMAReductions.R_mse_1348354_R1

/-! MSE 1348354: n! + 1 is a square only for n = 4, 5, 7 (n <= 150). -/

theorem OMA.solution : OMA.R_mse_1348354_R1.H1 := by
  unfold OMA.R_mse_1348354_R1.H1
  intro n m h150 h
  interval_cases n
  · exfalso
    norm_num at h
    have hlo : 1 ^ 2 < 2 := by norm_num
    have hhi : 2 < (2) ^ 2 := by norm_num
    have hsplit : m ≤ 1 ∨ 2 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1 ^ 2 < 2 := by norm_num
    have hhi : 2 < (2) ^ 2 := by norm_num
    have hsplit : m ≤ 1 ∨ 2 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1 ^ 2 < 3 := by norm_num
    have hhi : 3 < (2) ^ 2 := by norm_num
    have hsplit : m ≤ 1 ∨ 2 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2 ^ 2 < 7 := by norm_num
    have hhi : 7 < (3) ^ 2 := by norm_num
    have hsplit : m ≤ 2 ∨ 3 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · decide
  · decide
  · exfalso
    norm_num at h
    have hlo : 26 ^ 2 < 721 := by norm_num
    have hhi : 721 < (27) ^ 2 := by norm_num
    have hsplit : m ≤ 26 ∨ 27 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 26 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 27 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · decide
  · exfalso
    norm_num at h
    have hlo : 200 ^ 2 < 40321 := by norm_num
    have hhi : 40321 < (201) ^ 2 := by norm_num
    have hsplit : m ≤ 200 ∨ 201 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 200 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 201 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 602 ^ 2 < 362881 := by norm_num
    have hhi : 362881 < (603) ^ 2 := by norm_num
    have hsplit : m ≤ 602 ∨ 603 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 602 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 603 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1904 ^ 2 < 3628801 := by norm_num
    have hhi : 3628801 < (1905) ^ 2 := by norm_num
    have hsplit : m ≤ 1904 ∨ 1905 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1904 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1905 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 6317 ^ 2 < 39916801 := by norm_num
    have hhi : 39916801 < (6318) ^ 2 := by norm_num
    have hsplit : m ≤ 6317 ∨ 6318 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 6317 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 6318 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 21886 ^ 2 < 479001601 := by norm_num
    have hhi : 479001601 < (21887) ^ 2 := by norm_num
    have hsplit : m ≤ 21886 ∨ 21887 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 21886 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 21887 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 78911 ^ 2 < 6227020801 := by norm_num
    have hhi : 6227020801 < (78912) ^ 2 := by norm_num
    have hsplit : m ≤ 78911 ∨ 78912 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 78911 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 78912 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 295259 ^ 2 < 87178291201 := by norm_num
    have hhi : 87178291201 < (295260) ^ 2 := by norm_num
    have hsplit : m ≤ 295259 ∨ 295260 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 295259 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 295260 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1143535 ^ 2 < 1307674368001 := by norm_num
    have hhi : 1307674368001 < (1143536) ^ 2 := by norm_num
    have hsplit : m ≤ 1143535 ∨ 1143536 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1143535 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1143536 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 4574143 ^ 2 < 20922789888001 := by norm_num
    have hhi : 20922789888001 < (4574144) ^ 2 := by norm_num
    have hsplit : m ≤ 4574143 ∨ 4574144 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 4574143 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4574144 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 18859677 ^ 2 < 355687428096001 := by norm_num
    have hhi : 355687428096001 < (18859678) ^ 2 := by norm_num
    have hsplit : m ≤ 18859677 ∨ 18859678 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 18859677 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 18859678 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 80014834 ^ 2 < 6402373705728001 := by norm_num
    have hhi : 6402373705728001 < (80014835) ^ 2 := by norm_num
    have hsplit : m ≤ 80014834 ∨ 80014835 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 80014834 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 80014835 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 348776576 ^ 2 < 121645100408832001 := by norm_num
    have hhi : 121645100408832001 < (348776577) ^ 2 := by norm_num
    have hsplit : m ≤ 348776576 ∨ 348776577 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 348776576 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 348776577 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1559776268 ^ 2 < 2432902008176640001 := by norm_num
    have hhi : 2432902008176640001 < (1559776269) ^ 2 := by norm_num
    have hsplit : m ≤ 1559776268 ∨ 1559776269 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1559776268 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1559776269 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 7147792818 ^ 2 < 51090942171709440001 := by norm_num
    have hhi : 51090942171709440001 < (7147792819) ^ 2 := by norm_num
    have hsplit : m ≤ 7147792818 ∨ 7147792819 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 7147792818 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 7147792819 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 33526120082 ^ 2 < 1124000727777607680001 := by norm_num
    have hhi : 1124000727777607680001 < (33526120083) ^ 2 := by norm_num
    have hsplit : m ≤ 33526120082 ∨ 33526120083 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 33526120082 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 33526120083 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 160785623545 ^ 2 < 25852016738884976640001 := by norm_num
    have hhi : 25852016738884976640001 < (160785623546) ^ 2 := by norm_num
    have hsplit : m ≤ 160785623545 ∨ 160785623546 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 160785623545 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 160785623546 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 787685471322 ^ 2 < 620448401733239439360001 := by norm_num
    have hhi : 620448401733239439360001 < (787685471323) ^ 2 := by norm_num
    have hsplit : m ≤ 787685471322 ∨ 787685471323 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 787685471322 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 787685471323 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3938427356614 ^ 2 < 15511210043330985984000001 := by norm_num
    have hhi : 15511210043330985984000001 < (3938427356615) ^ 2 := by norm_num
    have hsplit : m ≤ 3938427356614 ∨ 3938427356615 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3938427356614 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3938427356615 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 20082117944245 ^ 2 < 403291461126605635584000001 := by norm_num
    have hhi : 403291461126605635584000001 < (20082117944246) ^ 2 := by norm_num
    have hsplit : m ≤ 20082117944245 ∨ 20082117944246 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 20082117944245 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 20082117944246 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 104349745809073 ^ 2 < 10888869450418352160768000001 := by norm_num
    have hhi : 10888869450418352160768000001 < (104349745809074) ^ 2 := by norm_num
    have hsplit : m ≤ 104349745809073 ∨ 104349745809074 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 104349745809073 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 104349745809074 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 552166953567228 ^ 2 < 304888344611713860501504000001 := by norm_num
    have hhi : 304888344611713860501504000001 < (552166953567229) ^ 2 := by norm_num
    have hsplit : m ≤ 552166953567228 ∨ 552166953567229 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 552166953567228 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 552166953567229 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2973510046012910 ^ 2 < 8841761993739701954543616000001 := by norm_num
    have hhi : 8841761993739701954543616000001 < (2973510046012911) ^ 2 := by norm_num
    have hsplit : m ≤ 2973510046012910 ∨ 2973510046012911 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2973510046012910 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2973510046012911 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 16286585271694955 ^ 2 < 265252859812191058636308480000001 := by norm_num
    have hhi : 265252859812191058636308480000001 < (16286585271694956) ^ 2 := by norm_num
    have hsplit : m ≤ 16286585271694955 ∨ 16286585271694956 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 16286585271694955 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 16286585271694956 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 90679869067935485 ^ 2 < 8222838654177922817725562880000001 := by norm_num
    have hhi : 8222838654177922817725562880000001 < (90679869067935486) ^ 2 := by norm_num
    have hsplit : m ≤ 90679869067935485 ∨ 90679869067935486 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 90679869067935485 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 90679869067935486 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 512962802680363491 ^ 2 < 263130836933693530167218012160000001 := by norm_num
    have hhi : 263130836933693530167218012160000001 < (512962802680363492) ^ 2 := by norm_num
    have hsplit : m ≤ 512962802680363491 ∨ 512962802680363492 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 512962802680363491 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 512962802680363492 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2946746955341073478 ^ 2 < 8683317618811886495518194401280000001 := by norm_num
    have hhi : 8683317618811886495518194401280000001 < (2946746955341073479) ^ 2 := by norm_num
    have hsplit : m ≤ 2946746955341073478 ∨ 2946746955341073479 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2946746955341073478 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2946746955341073479 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 17182339742875652406 ^ 2 < 295232799039604140847618609643520000001 := by norm_num
    have hhi : 295232799039604140847618609643520000001 < (17182339742875652407) ^ 2 := by norm_num
    have hsplit : m ≤ 17182339742875652406 ∨ 17182339742875652407 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 17182339742875652406 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 17182339742875652407 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 101652092779175702171 ^ 2 < 10333147966386144929666651337523200000001 := by norm_num
    have hhi : 10333147966386144929666651337523200000001 < (101652092779175702172) ^ 2 := by norm_num
    have hsplit : m ≤ 101652092779175702171 ∨ 101652092779175702172 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 101652092779175702171 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 101652092779175702172 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 609912556675054213027 ^ 2 < 371993326789901217467999448150835200000001 := by norm_num
    have hhi : 371993326789901217467999448150835200000001 < (609912556675054213028) ^ 2 := by norm_num
    have hsplit : m ≤ 609912556675054213027 ∨ 609912556675054213028 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 609912556675054213027 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 609912556675054213028 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3709953246501409085690 ^ 2 < 13763753091226345046315979581580902400000001 := by norm_num
    have hhi : 13763753091226345046315979581580902400000001 < (3709953246501409085691) ^ 2 := by norm_num
    have hsplit : m ≤ 3709953246501409085690 ∨ 3709953246501409085691 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3709953246501409085690 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3709953246501409085691 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 22869687743093501007951 ^ 2 < 523022617466601111760007224100074291200000001 := by norm_num
    have hhi : 523022617466601111760007224100074291200000001 < (22869687743093501007952) ^ 2 := by norm_num
    have hsplit : m ≤ 22869687743093501007951 ∨ 22869687743093501007952 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 22869687743093501007951 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 22869687743093501007952 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 142821154179615294686593 ^ 2 < 20397882081197443358640281739902897356800000001 := by norm_num
    have hhi : 20397882081197443358640281739902897356800000001 < (142821154179615294686594) ^ 2 := by norm_num
    have hsplit : m ≤ 142821154179615294686593 ∨ 142821154179615294686594 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 142821154179615294686593 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 142821154179615294686594 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 903280290523322408635610 ^ 2 < 815915283247897734345611269596115894272000000001 := by norm_num
    have hhi : 815915283247897734345611269596115894272000000001 < (903280290523322408635611) ^ 2 := by norm_num
    have hsplit : m ≤ 903280290523322408635610 ∨ 903280290523322408635611 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 903280290523322408635610 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 903280290523322408635611 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 5783815921445270815783609 ^ 2 < 33452526613163807108170062053440751665152000000001 := by norm_num
    have hhi : 33452526613163807108170062053440751665152000000001 < (5783815921445270815783610) ^ 2 := by norm_num
    have hsplit : m ≤ 5783815921445270815783609 ∨ 5783815921445270815783610 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 5783815921445270815783609 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5783815921445270815783610 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 37483411234209726053065805 ^ 2 < 1405006117752879898543142606244511569936384000000001 := by norm_num
    have hhi : 1405006117752879898543142606244511569936384000000001 < (37483411234209726053065806) ^ 2 := by norm_num
    have hsplit : m ≤ 37483411234209726053065805 ∨ 37483411234209726053065806 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 37483411234209726053065805 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 37483411234209726053065806 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 245795164849461258960674062 ^ 2 < 60415263063373835637355132068513997507264512000000001 := by norm_num
    have hhi : 60415263063373835637355132068513997507264512000000001 < (245795164849461258960674063) ^ 2 := by norm_num
    have hsplit : m ≤ 245795164849461258960674062 ∨ 245795164849461258960674063 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 245795164849461258960674062 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 245795164849461258960674063 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1630420674178430788228519563 ^ 2 < 2658271574788448768043625811014615890319638528000000001 := by norm_num
    have hhi : 2658271574788448768043625811014615890319638528000000001 < (1630420674178430788228519564) ^ 2 := by norm_num
    have hsplit : m ≤ 1630420674178430788228519563 ∨ 1630420674178430788228519564 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1630420674178430788228519563 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1630420674178430788228519564 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 10937194378152021970306618007 ^ 2 < 119622220865480194561963161495657715064383733760000000001 := by norm_num
    have hhi : 119622220865480194561963161495657715064383733760000000001 < (10937194378152021970306618008) ^ 2 := by norm_num
    have hsplit : m ≤ 10937194378152021970306618007 ∨ 10937194378152021970306618008 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 10937194378152021970306618007 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10937194378152021970306618008 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 74179661362209580727623742159 ^ 2 < 5502622159812088949850305428800254892961651752960000000001 := by norm_num
    have hhi : 5502622159812088949850305428800254892961651752960000000001 < (74179661362209580727623742160) ^ 2 := by norm_num
    have hsplit : m ≤ 74179661362209580727623742159 ∨ 74179661362209580727623742160 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 74179661362209580727623742159 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 74179661362209580727623742160 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 508550136674023695658451670185 ^ 2 < 258623241511168180642964355153611979969197632389120000000001 := by norm_num
    have hhi : 258623241511168180642964355153611979969197632389120000000001 < (508550136674023695658451670186) ^ 2 := by norm_num
    have hsplit : m ≤ 508550136674023695658451670185 ∨ 508550136674023695658451670186 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 508550136674023695658451670185 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 508550136674023695658451670186 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3523338699662022653505900576721 ^ 2 < 12413915592536072670862289047373375038521486354677760000000001 := by norm_num
    have hhi : 12413915592536072670862289047373375038521486354677760000000001 < (3523338699662022653505900576722) ^ 2 := by norm_num
    have hsplit : m ≤ 3523338699662022653505900576721 ∨ 3523338699662022653505900576722 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3523338699662022653505900576721 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3523338699662022653505900576722 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 24663370897634158574541304037050 ^ 2 < 608281864034267560872252163321295376887552831379210240000000001 := by norm_num
    have hhi : 608281864034267560872252163321295376887552831379210240000000001 < (24663370897634158574541304037051) ^ 2 := by norm_num
    have hsplit : m ≤ 24663370897634158574541304037050 ∨ 24663370897634158574541304037051 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 24663370897634158574541304037050 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 24663370897634158574541304037051 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 174396368086360611696209329639024 ^ 2 < 30414093201713378043612608166064768844377641568960512000000000001 := by norm_num
    have hhi : 30414093201713378043612608166064768844377641568960512000000000001 < (174396368086360611696209329639025) ^ 2 := by norm_num
    have hsplit : m ≤ 174396368086360611696209329639024 ∨ 174396368086360611696209329639025 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 174396368086360611696209329639024 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 174396368086360611696209329639025 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1245439180886558699493562057691804 ^ 2 < 1551118753287382280224243016469303211063259720016986112000000000001 := by norm_num
    have hhi : 1551118753287382280224243016469303211063259720016986112000000000001 < (1245439180886558699493562057691805) ^ 2 := by norm_num
    have hsplit : m ≤ 1245439180886558699493562057691804 ∨ 1245439180886558699493562057691805 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1245439180886558699493562057691804 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1245439180886558699493562057691805 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 8980989654316715588967781706572076 ^ 2 < 80658175170943878571660636856403766975289505440883277824000000000001 := by norm_num
    have hhi : 80658175170943878571660636856403766975289505440883277824000000000001 < (8980989654316715588967781706572077) ^ 2 := by norm_num
    have hsplit : m ≤ 8980989654316715588967781706572076 ∨ 8980989654316715588967781706572077 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 8980989654316715588967781706572076 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 8980989654316715588967781706572077 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 65382591597917144387816492317568177 ^ 2 < 4274883284060025564298013753389399649690343788366813724672000000000001 := by norm_num
    have hhi : 4274883284060025564298013753389399649690343788366813724672000000000001 < (65382591597917144387816492317568178) ^ 2 := by norm_num
    have hsplit : m ≤ 65382591597917144387816492317568177 ∨ 65382591597917144387816492317568178 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 65382591597917144387816492317568177 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 65382591597917144387816492317568178 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 480461962427038942460267525096444474 ^ 2 < 230843697339241380472092742683027581083278564571807941132288000000000001 := by norm_num
    have hhi : 230843697339241380472092742683027581083278564571807941132288000000000001 < (480461962427038942460267525096444475) ^ 2 := by norm_num
    have hsplit : m ≤ 480461962427038942460267525096444474 ∨ 480461962427038942460267525096444475 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 480461962427038942460267525096444474 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 480461962427038942460267525096444475 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3563201278858419461033351267854721464 ^ 2 < 12696403353658275925965100847566516959580321051449436762275840000000000001 := by norm_num
    have hhi : 12696403353658275925965100847566516959580321051449436762275840000000000001 < (3563201278858419461033351267854721465) ^ 2 := by norm_num
    have hsplit : m ≤ 3563201278858419461033351267854721464 ∨ 3563201278858419461033351267854721465 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3563201278858419461033351267854721464 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3563201278858419461033351267854721465 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 26664556771205919519070097139612996000 ^ 2 < 710998587804863451854045647463724949736497978881168458687447040000000000001 := by norm_num
    have hhi : 710998587804863451854045647463724949736497978881168458687447040000000000001 < (26664556771205919519070097139612996001) ^ 2 := by norm_num
    have hsplit : m ≤ 26664556771205919519070097139612996000 ∨ 26664556771205919519070097139612996001 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 26664556771205919519070097139612996000 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 26664556771205919519070097139612996001 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 201312988912482288333668455069536465757 ^ 2 < 40526919504877216755680601905432322134980384796226602145184481280000000000001 := by norm_num
    have hhi : 40526919504877216755680601905432322134980384796226602145184481280000000000001 < (201312988912482288333668455069536465758) ^ 2 := by norm_num
    have hsplit : m ≤ 201312988912482288333668455069536465757 ∨ 201312988912482288333668455069536465758 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 201312988912482288333668455069536465757 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 201312988912482288333668455069536465758 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1533154046820761769413164705689608744377 ^ 2 < 2350561331282878571829474910515074683828862318181142924420699914240000000000001 := by norm_num
    have hhi : 2350561331282878571829474910515074683828862318181142924420699914240000000000001 < (1533154046820761769413164705689608744378) ^ 2 := by norm_num
    have hsplit : m ≤ 1533154046820761769413164705689608744377 ∨ 1533154046820761769413164705689608744378 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1533154046820761769413164705689608744377 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1533154046820761769413164705689608744378 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 11776379687564843276211019969710858039009 ^ 2 < 138683118545689835737939019720389406345902876772687432540821294940160000000000001 := by norm_num
    have hhi : 138683118545689835737939019720389406345902876772687432540821294940160000000000001 < (11776379687564843276211019969710858039010) ^ 2 := by norm_num
    have hsplit : m ≤ 11776379687564843276211019969710858039009 ∨ 11776379687564843276211019969710858039010 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 11776379687564843276211019969710858039009 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 11776379687564843276211019969710858039010 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 91219444817107882594696857529818207676198 ^ 2 < 8320987112741390144276341183223364380754172606361245952449277696409600000000000001 := by norm_num
    have hhi : 8320987112741390144276341183223364380754172606361245952449277696409600000000000001 < (91219444817107882594696857529818207676199) ^ 2 := by norm_num
    have hsplit : m ≤ 91219444817107882594696857529818207676198 ∨ 91219444817107882594696857529818207676199 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 91219444817107882594696857529818207676198 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 91219444817107882594696857529818207676199 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 712446639319201784948673912308403605115342 ^ 2 < 507580213877224798800856812176625227226004528988036003099405939480985600000000000001 := by norm_num
    have hhi : 507580213877224798800856812176625227226004528988036003099405939480985600000000000001 < (712446639319201784948673912308403605115343) ^ 2 := by norm_num
    have hsplit : m ≤ 712446639319201784948673912308403605115342 ∨ 712446639319201784948673912308403605115343 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 712446639319201784948673912308403605115342 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 712446639319201784948673912308403605115343 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 5609810447812647575362248801595614968784558 ^ 2 < 31469973260387937525653122354950764088012280797258232192163168247821107200000000000001 := by norm_num
    have hhi : 31469973260387937525653122354950764088012280797258232192163168247821107200000000000001 < (5609810447812647575362248801595614968784559) ^ 2 := by norm_num
    have hsplit : m ≤ 5609810447812647575362248801595614968784558 ∨ 5609810447812647575362248801595614968784559 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 5609810447812647575362248801595614968784558 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5609810447812647575362248801595614968784559 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 44526490041372451122965980435912297622389065 ^ 2 < 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000001 := by norm_num
    have hhi : 1982608315404440064116146708361898137544773690227268628106279599612729753600000000000001 < (44526490041372451122965980435912297622389066) ^ 2 := by norm_num
    have hsplit : m ≤ 44526490041372451122965980435912297622389065 ∨ 44526490041372451122965980435912297622389066 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 44526490041372451122965980435912297622389065 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 44526490041372451122965980435912297622389066 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 356211920330979608983727843487298380979112523 ^ 2 < 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000001 := by norm_num
    have hhi : 126886932185884164103433389335161480802865516174545192198801894375214704230400000000000001 < (356211920330979608983727843487298380979112524) ^ 2 := by norm_num
    have hsplit : m ≤ 356211920330979608983727843487298380979112523 ∨ 356211920330979608983727843487298380979112524 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 356211920330979608983727843487298380979112523 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 356211920330979608983727843487298380979112524 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2871872314724746021942727901945240734448707786 ^ 2 < 8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000001 := by norm_num
    have hhi : 8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000001 < (2871872314724746021942727901945240734448707787) ^ 2 := by norm_num
    have hsplit : m ≤ 2871872314724746021942727901945240734448707786 ∨ 2871872314724746021942727901945240734448707787 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2871872314724746021942727901945240734448707786 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2871872314724746021942727901945240734448707787 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 23331200978034608323876057832648816217523382535 ^ 2 < 544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000001 := by norm_num
    have hhi : 544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000001 < (23331200978034608323876057832648816217523382536) ^ 2 := by norm_num
    have hsplit : m ≤ 23331200978034608323876057832648816217523382535 ∨ 23331200978034608323876057832648816217523382536 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 23331200978034608323876057832648816217523382535 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 23331200978034608323876057832648816217523382536 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 190974110596668796970008672429388554580114244205 ^ 2 < 36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000001 := by norm_num
    have hhi : 36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000001 < (190974110596668796970008672429388554580114244206) ^ 2 := by norm_num
    have hsplit : m ≤ 190974110596668796970008672429388554580114244205 ∨ 190974110596668796970008672429388554580114244206 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 190974110596668796970008672429388554580114244205 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 190974110596668796970008672429388554580114244206 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1574812859496908794403637793960093262759360945119 ^ 2 < 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000001 := by norm_num
    have hhi : 2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000001 < (1574812859496908794403637793960093262759360945120) ^ 2 := by norm_num
    have hsplit : m ≤ 1574812859496908794403637793960093262759360945119 ∨ 1574812859496908794403637793960093262759360945120 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1574812859496908794403637793960093262759360945119 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1574812859496908794403637793960093262759360945120 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 13081378078327271990661335578798848847474255303826 ^ 2 < 171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000001 := by norm_num
    have hhi : 171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000001 < (13081378078327271990661335578798848847474255303827) ^ 2 := by norm_num
    have hsplit : m ≤ 13081378078327271990661335578798848847474255303826 ∨ 13081378078327271990661335578798848847474255303827 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 13081378078327271990661335578798848847474255303826 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 13081378078327271990661335578798848847474255303827 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 109446661301155695857080695109221322834464193656741 ^ 2 < 11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000001 := by norm_num
    have hhi : 11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000001 < (109446661301155695857080695109221322834464193656742) ^ 2 := by norm_num
    have hsplit : m ≤ 109446661301155695857080695109221322834464193656741 ∨ 109446661301155695857080695109221322834464193656742 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 109446661301155695857080695109221322834464193656741 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 109446661301155695857080695109221322834464193656742 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 922213960297642814598347871007016379244405330655250 ^ 2 < 850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000001 := by norm_num
    have hhi : 850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000001 < (922213960297642814598347871007016379244405330655251) ^ 2 := by norm_num
    have hsplit : m ≤ 922213960297642814598347871007016379244405330655250 ∨ 922213960297642814598347871007016379244405330655251 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 922213960297642814598347871007016379244405330655250 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 922213960297642814598347871007016379244405330655251 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 7825244940376376925358096892704591704511772131306815 ^ 2 < 61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000001 := by norm_num
    have hhi : 61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000001 < (7825244940376376925358096892704591704511772131306816) ^ 2 := by norm_num
    have hsplit : m ≤ 7825244940376376925358096892704591704511772131306815 ∨ 7825244940376376925358096892704591704511772131306816 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 7825244940376376925358096892704591704511772131306815 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 7825244940376376925358096892704591704511772131306816 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 66858922078602825324590583356376523422703411874063526 ^ 2 < 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000001 := by norm_num
    have hhi : 4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000001 < (66858922078602825324590583356376523422703411874063527) ^ 2 := by norm_num
    have hsplit : m ≤ 66858922078602825324590583356376523422703411874063526 ∨ 66858922078602825324590583356376523422703411874063527 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 66858922078602825324590583356376523422703411874063526 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 66858922078602825324590583356376523422703411874063527 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 575142194723999224356836312510183507170717503745407529 ^ 2 < 330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000001 := by norm_num
    have hhi : 330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000001 < (575142194723999224356836312510183507170717503745407530) ^ 2 := by norm_num
    have hsplit : m ≤ 575142194723999224356836312510183507170717503745407529 ∨ 575142194723999224356836312510183507170717503745407530 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 575142194723999224356836312510183507170717503745407529 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 575142194723999224356836312510183507170717503745407530 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 4980877514193196669713282991946078429827937232372941867 ^ 2 < 24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000001 := by norm_num
    have hhi : 24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000001 < (4980877514193196669713282991946078429827937232372941868) ^ 2 := by norm_num
    have hsplit : m ≤ 4980877514193196669713282991946078429827937232372941867 ∨ 4980877514193196669713282991946078429827937232372941868 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 4980877514193196669713282991946078429827937232372941867 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4980877514193196669713282991946078429827937232372941868 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 43422283469044442400520987277954690033900570230313299933 ^ 2 < 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000001 := by norm_num
    have hhi : 1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000001 < (43422283469044442400520987277954690033900570230313299934) ^ 2 := by norm_num
    have hsplit : m ≤ 43422283469044442400520987277954690033900570230313299933 ∨ 43422283469044442400520987277954690033900570230313299934 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 43422283469044442400520987277954690033900570230313299933 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 43422283469044442400520987277954690033900570230313299934 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 381028991060110634246276414878912279469899189376847948137 ^ 2 < 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000001 := by norm_num
    have hhi : 145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000001 < (381028991060110634246276414878912279469899189376847948138) ^ 2 := by norm_num
    have hsplit : m ≤ 381028991060110634246276414878912279469899189376847948137 ∨ 381028991060110634246276414878912279469899189376847948138 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 381028991060110634246276414878912279469899189376847948137 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 381028991060110634246276414878912279469899189376847948138 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3365156932181068109459677272856044111292549448241189337343 ^ 2 < 11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000001 := by norm_num
    have hhi : 11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000001 < (3365156932181068109459677272856044111292549448241189337344) ^ 2 := by norm_num
    have hsplit : m ≤ 3365156932181068109459677272856044111292549448241189337343 ∨ 3365156932181068109459677272856044111292549448241189337344 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3365156932181068109459677272856044111292549448241189337343 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3365156932181068109459677272856044111292549448241189337344 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 29910169058002623210200515287548862104836069367192860122492 ^ 2 < 894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000001 := by norm_num
    have hhi : 894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000001 < (29910169058002623210200515287548862104836069367192860122493) ^ 2 := by norm_num
    have hsplit : m ≤ 29910169058002623210200515287548862104836069367192860122492 ∨ 29910169058002623210200515287548862104836069367192860122493 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 29910169058002623210200515287548862104836069367192860122492 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 29910169058002623210200515287548862104836069367192860122493 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 267524684928818862621490012042605003730753817304274266583374 ^ 2 < 71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000001 := by norm_num
    have hhi : 71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000001 < (267524684928818862621490012042605003730753817304274266583375) ^ 2 := by norm_num
    have hsplit : m ≤ 267524684928818862621490012042605003730753817304274266583374 ∨ 267524684928818862621490012042605003730753817304274266583375 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 267524684928818862621490012042605003730753817304274266583374 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 267524684928818862621490012042605003730753817304274266583375 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2407722164359369763593410108383445033576784355738468399250368 ^ 2 < 5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001 := by norm_num
    have hhi : 5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000001 < (2407722164359369763593410108383445033576784355738468399250369) ^ 2 := by norm_num
    have hsplit : m ≤ 2407722164359369763593410108383445033576784355738468399250368 ∨ 2407722164359369763593410108383445033576784355738468399250369 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2407722164359369763593410108383445033576784355738468399250368 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2407722164359369763593410108383445033576784355738468399250369 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 21802851503903891305843592056331800458090082265244558375673041 ^ 2 < 475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000001 := by norm_num
    have hhi : 475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000001 < (21802851503903891305843592056331800458090082265244558375673042) ^ 2 := by norm_num
    have hsplit : m ≤ 21802851503903891305843592056331800458090082265244558375673041 ∨ 21802851503903891305843592056331800458090082265244558375673042 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 21802851503903891305843592056331800458090082265244558375673041 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 21802851503903891305843592056331800458090082265244558375673042 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 198633430462262788036763464177703883166690275063913206990548481 ^ 2 < 39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000001 := by norm_num
    have hhi : 39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000001 < (198633430462262788036763464177703883166690275063913206990548482) ^ 2 := by norm_num
    have hsplit : m ≤ 198633430462262788036763464177703883166690275063913206990548481 ∨ 198633430462262788036763464177703883166690275063913206990548482 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 198633430462262788036763464177703883166690275063913206990548481 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 198633430462262788036763464177703883166690275063913206990548482 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1820505461284132832359203813645046756110583331925714370170257092 ^ 2 < 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000001 := by norm_num
    have hhi : 3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000001 < (1820505461284132832359203813645046756110583331925714370170257093) ^ 2 := by norm_num
    have hsplit : m ≤ 1820505461284132832359203813645046756110583331925714370170257092 ∨ 1820505461284132832359203813645046756110583331925714370170257093 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1820505461284132832359203813645046756110583331925714370170257092 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1820505461284132832359203813645046756110583331925714370170257093 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 16784231035053557904028966906346483792025484094796637394973403970 ^ 2 < 281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000001 := by norm_num
    have hhi : 281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000001 < (16784231035053557904028966906346483792025484094796637394973403971) ^ 2 := by norm_num
    have hsplit : m ≤ 16784231035053557904028966906346483792025484094796637394973403970 ∨ 16784231035053557904028966906346483792025484094796637394973403971 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 16784231035053557904028966906346483792025484094796637394973403970 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 16784231035053557904028966906346483792025484094796637394973403971 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 155650555359345674201535001388480503193835670087005087695666582899 ^ 2 < 24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000001 := by norm_num
    have hhi : 24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000001 < (155650555359345674201535001388480503193835670087005087695666582900) ^ 2 := by norm_num
    have hsplit : m ≤ 155650555359345674201535001388480503193835670087005087695666582899 ∨ 155650555359345674201535001388480503193835670087005087695666582900 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 155650555359345674201535001388480503193835670087005087695666582899 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 155650555359345674201535001388480503193835670087005087695666582900 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1451811729660401840498379775717372701145990271033308799231637667601 ^ 2 < 2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000001 := by norm_num
    have hhi : 2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000001 < (1451811729660401840498379775717372701145990271033308799231637667602) ^ 2 := by norm_num
    have hsplit : m ≤ 1451811729660401840498379775717372701145990271033308799231637667601 ∨ 1451811729660401840498379775717372701145990271033308799231637667602 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1451811729660401840498379775717372701145990271033308799231637667601 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1451811729660401840498379775717372701145990271033308799231637667602 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 13619201234191322393627253212934023042404388731461906952430812397994 ^ 2 < 185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000001 := by norm_num
    have hhi : 185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000001 < (13619201234191322393627253212934023042404388731461906952430812397995) ^ 2 := by norm_num
    have hsplit : m ≤ 13619201234191322393627253212934023042404388731461906952430812397994 ∨ 13619201234191322393627253212934023042404388731461906952430812397995 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 13619201234191322393627253212934023042404388731461906952430812397994 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 13619201234191322393627253212934023042404388731461906952430812397995 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 128483287477042947436606854413089420338280480054241478815100633956558 ^ 2 < 16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000001 := by norm_num
    have hhi : 16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000001 < (128483287477042947436606854413089420338280480054241478815100633956559) ^ 2 := by norm_num
    have hsplit : m ≤ 128483287477042947436606854413089420338280480054241478815100633956558 ∨ 128483287477042947436606854413089420338280480054241478815100633956559 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 128483287477042947436606854413089420338280480054241478815100633956558 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 128483287477042947436606854413089420338280480054241478815100633956559 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1218899489080933816973227253068021382231629321448981884930371490328689 ^ 2 < 1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000001 := by norm_num
    have hhi : 1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000001 < (1218899489080933816973227253068021382231629321448981884930371490328690) ^ 2 := by norm_num
    have hsplit : m ≤ 1218899489080933816973227253068021382231629321448981884930371490328689 ∨ 1218899489080933816973227253068021382231629321448981884930371490328690 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1218899489080933816973227253068021382231629321448981884930371490328689 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1218899489080933816973227253068021382231629321448981884930371490328690 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 11627560052213890684239693812535151882288553865765313903995958273943586 ^ 2 < 135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000001 := by norm_num
    have hhi : 135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000001 < (11627560052213890684239693812535151882288553865765313903995958273943587) ^ 2 := by norm_num
    have hsplit : m ≤ 11627560052213890684239693812535151882288553865765313903995958273943586 ∨ 11627560052213890684239693812535151882288553865765313903995958273943587 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 11627560052213890684239693812535151882288553865765313903995958273943586 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 11627560052213890684239693812535151882288553865765313903995958273943587 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 111527638075238136262755547542307772029800712447380847367329167783382104 ^ 2 < 12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000001 := by norm_num
    have hhi : 12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000001 < (111527638075238136262755547542307772029800712447380847367329167783382105) ^ 2 := by norm_num
    have hsplit : m ≤ 111527638075238136262755547542307772029800712447380847367329167783382104 ∨ 111527638075238136262755547542307772029800712447380847367329167783382105 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 111527638075238136262755547542307772029800712447380847367329167783382104 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 111527638075238136262755547542307772029800712447380847367329167783382105 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1075533591796017115343430456551200439746548977577162936545074776552498754 ^ 2 < 1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000001 := by norm_num
    have hhi : 1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000001 < (1075533591796017115343430456551200439746548977577162936545074776552498755) ^ 2 := by norm_num
    have hsplit : m ≤ 1075533591796017115343430456551200439746548977577162936545074776552498754 ∨ 1075533591796017115343430456551200439746548977577162936545074776552498755 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1075533591796017115343430456551200439746548977577162936545074776552498754 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1075533591796017115343430456551200439746548977577162936545074776552498755 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 10427685057848376925507942191442630012584828624363222101172323570579332599 ^ 2 < 108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000001 := by norm_num
    have hhi : 108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000001 < (10427685057848376925507942191442630012584828624363222101172323570579332600) ^ 2 := by norm_num
    have hsplit : m ≤ 10427685057848376925507942191442630012584828624363222101172323570579332599 ∨ 10427685057848376925507942191442630012584828624363222101172323570579332600 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 10427685057848376925507942191442630012584828624363222101172323570579332599 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10427685057848376925507942191442630012584828624363222101172323570579332600 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 101636501751285493870798488028947073709983082260934656117721845292980988580 ^ 2 < 10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000001 := by norm_num
    have hhi : 10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000001 < (101636501751285493870798488028947073709983082260934656117721845292980988581) ^ 2 := by norm_num
    have hsplit : m ≤ 101636501751285493870798488028947073709983082260934656117721845292980988580 ∨ 101636501751285493870798488028947073709983082260934656117721845292980988581 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 101636501751285493870798488028947073709983082260934656117721845292980988580 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 101636501751285493870798488028947073709983082260934656117721845292980988581 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 995830274128553338795685900500337369492022050359737013283228306377142743139 ^ 2 < 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000001 := by norm_num
    have hhi : 991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000001 < (995830274128553338795685900500337369492022050359737013283228306377142743140) ^ 2 := by norm_num
    have hsplit : m ≤ 995830274128553338795685900500337369492022050359737013283228306377142743139 ∨ 995830274128553338795685900500337369492022050359737013283228306377142743140 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 995830274128553338795685900500337369492022050359737013283228306377142743139 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 995830274128553338795685900500337369492022050359737013283228306377142743140 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 9807790764615756210934052418079289148346460527555220609613824741800936687334 ^ 2 < 96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000001 := by norm_num
    have hhi : 96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000001 < (9807790764615756210934052418079289148346460527555220609613824741800936687335) ^ 2 := by norm_num
    have hsplit : m ≤ 9807790764615756210934052418079289148346460527555220609613824741800936687334 ∨ 9807790764615756210934052418079289148346460527555220609613824741800936687335 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 9807790764615756210934052418079289148346460527555220609613824741800936687334 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 9807790764615756210934052418079289148346460527555220609613824741800936687335 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 97092175013660332284448160034192795594426266264944604365617979012105653222056 ^ 2 < 9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000001 := by norm_num
    have hhi : 9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000001 < (97092175013660332284448160034192795594426266264944604365617979012105653222057) ^ 2 := by norm_num
    have hsplit : m ≤ 97092175013660332284448160034192795594426266264944604365617979012105653222056 ∨ 97092175013660332284448160034192795594426266264944604365617979012105653222057 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 97092175013660332284448160034192795594426266264944604365617979012105653222056 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 97092175013660332284448160034192795594426266264944604365617979012105653222057 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 966054943799492973133000870362309068674974070396662776244736194062917963496762 ^ 2 < 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000001 := by norm_num
    have hhi : 933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000001 < (966054943799492973133000870362309068674974070396662776244736194062917963496763) ^ 2 := by norm_num
    have hsplit : m ≤ 966054943799492973133000870362309068674974070396662776244736194062917963496762 ∨ 966054943799492973133000870362309068674974070396662776244736194062917963496763 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 966054943799492973133000870362309068674974070396662776244736194062917963496762 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 966054943799492973133000870362309068674974070396662776244736194062917963496763 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 9660549437994929731330008703623090686749740703966627762447361940629179634967623 ^ 2 < 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000001 := by norm_num
    have hhi : 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000001 < (9660549437994929731330008703623090686749740703966627762447361940629179634967624) ^ 2 := by norm_num
    have hsplit : m ≤ 9660549437994929731330008703623090686749740703966627762447361940629179634967623 ∨ 9660549437994929731330008703623090686749740703966627762447361940629179634967624 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 9660549437994929731330008703623090686749740703966627762447361940629179634967623 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 9660549437994929731330008703623090686749740703966627762447361940629179634967624 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 97087320283538361860527309219842556706614048406497393159303888737041105661341886 ^ 2 < 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000001 := by norm_num
    have hhi : 9425947759838359420851623124482936749562312794702543768327889353416977599316221476503087861591808346911623490003549599583369706302603264000000000000000000000001 < (97087320283538361860527309219842556706614048406497393159303888737041105661341887) ^ 2 := by norm_num
    have hsplit : m ≤ 97087320283538361860527309219842556706614048406497393159303888737041105661341886 ∨ 97087320283538361860527309219842556706614048406497393159303888737041105661341887 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 97087320283538361860527309219842556706614048406497393159303888737041105661341886 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 97087320283538361860527309219842556706614048406497393159303888737041105661341887 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 980533870655936423948625541326149462775640364901662691744776797397063645922018558 ^ 2 < 961446671503512660926865558697259548455355905059659464369444714048531715130254590603314961882364451384985595980362059157503710042865532928000000000000000000000001 := by norm_num
    have hhi : 961446671503512660926865558697259548455355905059659464369444714048531715130254590603314961882364451384985595980362059157503710042865532928000000000000000000000001 < (980533870655936423948625541326149462775640364901662691744776797397063645922018559) ^ 2 := by norm_num
    have hsplit : m ≤ 980533870655936423948625541326149462775640364901662691744776797397063645922018558 ∨ 980533870655936423948625541326149462775640364901662691744776797397063645922018559 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 980533870655936423948625541326149462775640364901662691744776797397063645922018558 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 980533870655936423948625541326149462775640364901662691744776797397063645922018559 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 9951331929187258502732236960185323062286269196016882430577798916700031964531492841 ^ 2 < 99029007164861804075467152545817733490901658221144924830052805546998766658416222832141441073883538492653516385977292093222882134415149891584000000000000000000000001 := by norm_num
    have hhi : 99029007164861804075467152545817733490901658221144924830052805546998766658416222832141441073883538492653516385977292093222882134415149891584000000000000000000000001 < (9951331929187258502732236960185323062286269196016882430577798916700031964531492842) ^ 2 := by norm_num
    have hsplit : m ≤ 9951331929187258502732236960185323062286269196016882430577798916700031964531492841 ∨ 9951331929187258502732236960185323062286269196016882430577798916700031964531492842 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 9951331929187258502732236960185323062286269196016882430577798916700031964531492841 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 9951331929187258502732236960185323062286269196016882430577798916700031964531492842 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 101484071386329527885209097242248445236636861390059750092770501250120539741035912275 ^ 2 < 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000001 := by norm_num
    have hhi : 10299016745145627623848583864765044283053772454999072182325491776887871732475287174542709871683888003235965704141638377695179741979175588724736000000000000000000000001 < (101484071386329527885209097242248445236636861390059750092770501250120539741035912276) ^ 2 := by norm_num
    have hsplit : m ≤ 101484071386329527885209097242248445236636861390059750092770501250120539741035912275 ∨ 101484071386329527885209097242248445236636861390059750092770501250120539741035912276 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 101484071386329527885209097242248445236636861390059750092770501250120539741035912275 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 101484071386329527885209097242248445236636861390059750092770501250120539741035912276 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1039902283024847917130442479668355681880681037149513624575745076720460749316250325718 ^ 2 < 1081396758240290900504101305800329649720646107774902579144176636573226531909905153326984536526808240339776398934872029657993872907813436816097280000000000000000000000001 := by norm_num
    have hhi : 1081396758240290900504101305800329649720646107774902579144176636573226531909905153326984536526808240339776398934872029657993872907813436816097280000000000000000000000001 < (1039902283024847917130442479668355681880681037149513624575745076720460749316250325719) ^ 2 := by norm_num
    have hsplit : m ≤ 1039902283024847917130442479668355681880681037149513624575745076720460749316250325718 ∨ 1039902283024847917130442479668355681880681037149513624575745076720460749316250325719 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1039902283024847917130442479668355681880681037149513624575745076720460749316250325718 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1039902283024847917130442479668355681880681037149513624575745076720460749316250325719 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 10706449288791818466268336278478032542357250736600016133856467330324429824323778312632 ^ 2 < 114628056373470835453434738414834942870388487424139673389282723476762012382449946252660360871841673476016298287096435143747350528228224302506311680000000000000000000000001 := by norm_num
    have hhi : 114628056373470835453434738414834942870388487424139673389282723476762012382449946252660360871841673476016298287096435143747350528228224302506311680000000000000000000000001 < (10706449288791818466268336278478032542357250736600016133856467330324429824323778312633) ^ 2 := by norm_num
    have hsplit : m ≤ 10706449288791818466268336278478032542357250736600016133856467330324429824323778312632 ∨ 10706449288791818466268336278478032542357250736600016133856467330324429824323778312633 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 10706449288791818466268336278478032542357250736600016133856467330324429824323778312632 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10706449288791818466268336278478032542357250736600016133856467330324429824323778312633 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 110748372592834877256996271322478239333596957884433122790811629506376644324689283182593 ^ 2 < 12265202031961379393517517010387338887131568154382945052653251412013535324922144249034658613287059061933743916719318560380966506520420000368175349760000000000000000000000001 := by norm_num
    have hhi : 12265202031961379393517517010387338887131568154382945052653251412013535324922144249034658613287059061933743916719318560380966506520420000368175349760000000000000000000000001 < (110748372592834877256996271322478239333596957884433122790811629506376644324689283182594) ^ 2 := by norm_num
    have hsplit : m ≤ 110748372592834877256996271322478239333596957884433122790811629506376644324689283182593 ∨ 110748372592834877256996271322478239333596957884433122790811629506376644324689283182594 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 110748372592834877256996271322478239333596957884433122790811629506376644324689283182593 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 110748372592834877256996271322478239333596957884433122790811629506376644324689283182594 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067062 ^ 2 < 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000001 := by norm_num
    have hhi : 1324641819451828974499891837121832599810209360673358065686551152497461815091591578895743130235002378688844343005686404521144382704205360039762937774080000000000000000000000001 < (1150930849118151396203444749571140056142251512738730748889046422484306994948185555067063) ^ 2 := by norm_num
    have hsplit : m ≤ 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067062 ∨ 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067063 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067062 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1150930849118151396203444749571140056142251512738730748889046422484306994948185555067063 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767525 ^ 2 < 144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000001 := by norm_num
    have hhi : 144385958320249358220488210246279753379312820313396029159834075622223337844983482099636001195615259277084033387619818092804737714758384244334160217374720000000000000000000000001 < (12016070835354182374265387937522069627669489723001090285796577272391092565383658077767526) ^ 2 := by norm_num
    have hsplit : m ≤ 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767525 ∨ 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767526 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767525 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 12016070835354182374265387937522069627669489723001090285796577272391092565383658077767526 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278713 ^ 2 < 15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000001 := by norm_num
    have hhi : 15882455415227429404253703127090772871724410234473563207581748318444567162948183030959960131517678520479243672638179990208521148623422266876757623911219200000000000000000000000001 < (126025614123587707293295876079117512537385342131235696615275004912895251195083773777278714) ^ 2 := by norm_num
    have hsplit : m ≤ 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278713 ∨ 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278714 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278713 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 126025614123587707293295876079117512537385342131235696615275004912895251195083773777278714 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317021 ^ 2 < 1762952551090244663872161047107075788761409536026565516041574063347346955087248316436555574598462315773196047662837978913145847497199871623320096254145331200000000000000000000000001 := by norm_num
    have hhi : 1762952551090244663872161047107075788761409536026565516041574063347346955087248316436555574598462315773196047662837978913145847497199871623320096254145331200000000000000000000000001 < (1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317022) ^ 2 := by norm_num
    have hsplit : m ≤ 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317021 ∨ 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317022 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317021 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1327762234396747957102518441431304475318248542810307723245281586507737091174592866966317022 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402124 ^ 2 < 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000001 := by norm_num
    have hhi : 197450685722107402353682037275992488341277868034975337796656295094902858969771811440894224355027779366597957338237853638272334919686385621811850780464277094400000000000000000000000001 < (14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402125) ^ 2 := by norm_num
    have hsplit : m ≤ 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402124 ∨ 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402125 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402124 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 14051714689748984593623962505239079868348052594780832925663847484470244491394851109614402125 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108025 ^ 2 < 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000001 := by norm_num
    have hhi : 22311927486598136465966070212187151182564399087952213171022161345724023063584214692821047352118139068425569179220877461124773845924561575264739138192463311667200000000000000000000000001 < (149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108026) ^ 2 := by norm_num
    have hsplit : m ≤ 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108025 ∨ 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108026 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108025 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 149371776070977131787360943527332592927665828376130329195744662120431138890413125151274108026 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729278 ^ 2 < 2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000001 := by norm_num
    have hhi : 2543559733472187557120132004189335234812341496026552301496526393412538629248600474981599398141467853800514886431180030568224218435400019580180261753940817530060800000000000000000000000001 < (1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729279) ^ 2 := by norm_num
    have hsplit : m ≤ 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729278 ∨ 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729279 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729278 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1594854141754720953366019534553668567051878399708964981408759120209126426332307816057926729279 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539836 ^ 2 < 292509369349301569068815180481773552003419272043053514672100535242441942363589054622883930786268803187059211939585703515345785120071002251720730101703194015956992000000000000000000000000001 := by norm_num
    have hhi : 292509369349301569068815180481773552003419272043053514672100535242441942363589054622883930786268803187059211939585703515345785120071002251720730101703194015956992000000000000000000000000001 < (17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539837) ^ 2 := by norm_num
    have hsplit : m ≤ 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539836 ∨ 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539837 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539836 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 17102905289724946876810411380732062891250259623212799140339105513258487281478468744088870539837 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645156 ^ 2 < 33931086844518982011982560935885732032396635556994207701963662088123265314176330336254535971207181169698868584991941607780111073928236261199604691797570505851011072000000000000000000000000001 := by norm_num
    have hhi : 33931086844518982011982560935885732032396635556994207701963662088123265314176330336254535971207181169698868584991941607780111073928236261199604691797570505851011072000000000000000000000000001 < (184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645157) ^ 2 := by norm_num
    have hsplit : m ≤ 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645156 ∨ 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645157 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645156 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 184203927331962664677022195613714175289873806750604681693578915410549137313659497763356116645157 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023806 ^ 2 < 3969937160808720895401959629498630647790406360168322301129748464310422041758630649341780708631240196854767624444057168110272995649603642560353748940315749184568295424000000000000000000000000001 := by norm_num
    have hhi : 3969937160808720895401959629498630647790406360168322301129748464310422041758630649341780708631240196854767624444057168110272995649603642560353748940315749184568295424000000000000000000000000001 < (1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023807) ^ 2 := by norm_num
    have hsplit : m ≤ 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023806 ∨ 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023807 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023806 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1992470115411701951733529798121321620988521552635057139913674325787109866466242825099576545023807 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687104 ^ 2 < 468452584975429065657431236280838416439267950499862031533310318788629800927518416622330123618486343228862579684398745837012213486653229822121742374957258403779058860032000000000000000000000000001 := by norm_num
    have hhi : 468452584975429065657431236280838416439267950499862031533310318788629800927518416622330123618486343228862579684398745837012213486653229822121742374957258403779058860032000000000000000000000000001 < (21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687105) ^ 2 := by norm_num
    have hsplit : m ≤ 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687104 ∨ 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687105 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687104 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 21643765498993678240886932377778118080730791109571219221465841941270509626237168436808252299687105 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940584 ^ 2 < 55745857612076058813234317117419771556272886109483581752463927935846946310374691578057284710599874844234646982443450754604453404911734348832487342619913750049708004343808000000000000000000000000001 := by norm_num
    have hhi : 55745857612076058813234317117419771556272886109483581752463927935846946310374691578057284710599874844234646982443450754604453404911734348832487342619913750049708004343808000000000000000000000000001 < (236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940585) ^ 2 := by norm_num
    have hsplit : m ≤ 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940584 ∨ 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940585 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940584 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 236105606905206846282664890558362403647951978515981481952412322048434952117837438819546766063940585 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903971 ^ 2 < 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000001 := by norm_num
    have hhi : 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000001 < (2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903972) ^ 2 := by norm_num
    have hsplit : m ≤ 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903971 ∨ 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903972 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903971 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2586407337108586045310991770677553531245102834944805618026162911581903627374073073000747058630903972 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943684 ^ 2 < 809429852527344373968162284544935082997082306309701607045776233628497660426640521713391773997910182738287074185078904956856663439318382745047716214841147650721760223072092160000000000000000000000000001 := by norm_num
    have hhi : 809429852527344373968162284544935082997082306309701607045776233628497660426640521713391773997910182738287074185078904956856663439318382745047716214841147650721760223072092160000000000000000000000000001 < (28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943685) ^ 2 := by norm_num
    have hsplit : m ≤ 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943684 ∨ 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943685 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943684 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 28450480708194446498420909477453088843696131184392861798287792027400939901114803803008217644939943685 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398121 ^ 2 < 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000001 := by norm_num
    have hhi : 98750442008336013624115798714482080125644041369783596059584700502676714572050143649033796427745042294071023050579626404736512939596842694895821378210620013388054747214795243520000000000000000000000000001 < (314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398122) ^ 2 := by norm_num
    have hsplit : m ≤ 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398121 ∨ 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398122 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398121 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 314245830534529150853639626024900715446450496615794609384389709639185275103382116559145270275525398122 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403919 ^ 2 < 12146304367025329675766243241881295855454217088483382315328918161829235892362167668831156960612640202170735835221294047782591091570411651472186029519906261646730733907419814952960000000000000000000000000001 := by norm_num
    have hhi : 12146304367025329675766243241881295855454217088483382315328918161829235892362167668831156960612640202170735835221294047782591091570411651472186029519906261646730733907419814952960000000000000000000000000001 < (3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403920) ^ 2 := by norm_num
    have hsplit : m ≤ 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403919 ∨ 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403920 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403919 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3485154855530142677187466320446441357981127778882352371947192897165646416292211396888877799429663403920 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434922 ^ 2 < 1506141741511140879795014161993280686076322918971939407100785852066825250652908790935063463115967385069171243567440461925041295354731044782551067660468376444194611004520057054167040000000000000000000000000001 := by norm_num
    have hhi : 1506141741511140879795014161993280686076322918971939407100785852066825250652908790935063463115967385069171243567440461925041295354731044782551067660468376444194611004520057054167040000000000000000000000000001 < (38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434923) ^ 2 := by norm_num
    have hsplit : m ≤ 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434922 ∨ 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434923 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434922 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 38809042007129483893781565406865620834798797710240359699213981355783156401686990286633697030906986434923 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138022 ^ 2 < 188267717688892609974376770249160085759540364871492425887598231508353156331613598866882932889495923133646405445930057740630161919341380597818883457558547055524326375565007131770880000000000000000000000000000001 := by norm_num
    have hhi : 188267717688892609974376770249160085759540364871492425887598231508353156331613598866882932889495923133646405445930057740630161919341380597818883457558547055524326375565007131770880000000000000000000000000000001 < (433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138023) ^ 2 := by norm_num
    have hsplit : m ≤ 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138022 ∨ 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138023 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138022 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 433898280347932019750481702625682793859075389113838895819077693640544086702009849212692471607705240138023 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916338 ^ 2 < 23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000001 := by norm_num
    have hhi : 23721732428800468856771473051394170805702085973808045661837377170052497697783313457227249544076486314839447086187187275319400401837013955325179315652376928996065123321190898603130880000000000000000000000000000001 < (4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916339) ^ 2 := by norm_num
    have hsplit : m ≤ 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916338 ∨ 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916339 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916338 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4870496117317050983460516300138638445936066639921665763111864864036446435669658599725141682550247577916339 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949856 ^ 2 < 3012660018457659544809977077527059692324164918673621799053346900596667207618480809067860692097713761984609779945772783965563851033300772326297773087851869982500270661791244122597621760000000000000000000000000000001 := by norm_num
    have hhi : 3012660018457659544809977077527059692324164918673621799053346900596667207618480809067860692097713761984609779945772783965563851033300772326297773087851869982500270661791244122597621760000000000000000000000000000001 < (54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949857) ^ 2 := by norm_num
    have hsplit : m ≤ 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949856 ∨ 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949857 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949856 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 54887703709097355030423828870959689537912082325570463956237729988887076289282989288176887203138202686949857 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272107 ^ 2 < 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000001 := by norm_num
    have hhi : 385620482362580421735677065923463640617493109590223590278828403276373402575165543560686168588507361534030051833058916347592172932262498857766114955245039357760034644709279247692495585280000000000000000000000000000001 < (620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272108) ^ 2 := by norm_num
    have hsplit : m ≤ 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272107 ∨ 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272108 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272107 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 620983479943372102050500882162988260350351194250463657930138001878476335551284905635722956448403671923272108 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893445 ^ 2 < 49745042224772874403902341504126809639656611137138843145968864022652168932196355119328515747917449637889876686464600208839390308261862352651828829226610077151044469167497022952331930501120000000000000000000000000000001 := by norm_num
    have hhi : 49745042224772874403902341504126809639656611137138843145968864022652168932196355119328515747917449637889876686464600208839390308261862352651828829226610077151044469167497022952331930501120000000000000000000000000000001 < (7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893446) ^ 2 := by norm_num
    have hsplit : m ≤ 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893445 ∨ 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893446 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893445 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 7053016533709025299147106410823449994087596725083025726973329408654878990302885536026379940569044048063893446 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013456 ^ 2 < 6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000001 := by norm_num
    have hhi : 6466855489220473672507304395536485253155359447828049608975952322944781961185526165512707047229268452925683969240398027149120740074042105844737747799459310029635780991774612983803150965145600000000000000000000000000000001 < (80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013457) ^ 2 := by norm_num
    have hsplit : m ≤ 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013456 ∨ 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013457 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013456 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 80416761245529365527558583584154874873680620857944080101802405531450793299978593077470566506891983141786013457 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566655 ^ 2 < 847158069087882051098456875815279568163352087665474498775849754305766436915303927682164623187034167333264599970492141556534816949699515865660644961729169613882287309922474300878212776434073600000000000000000000000000000001 := by norm_num
    have hhi : 847158069087882051098456875815279568163352087665474498775849754305766436915303927682164623187034167333264599970492141556534816949699515865660644961729169613882287309922474300878212776434073600000000000000000000000000000001 < (920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566656) ^ 2 := by norm_num
    have hsplit : m ≤ 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566655 ∨ 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566656 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566655 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 920411901861271050295051027235109192713260449490524894719849952957721563028226802209569651348762810430819566656 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351532 ^ 2 < 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000001 := by norm_num
    have hhi : 111824865119600430744996307607616902997562475571842633838412167568361169672820118454045730260688510087990927196104962685462595837360336094267205134948250389032461924909766607715924086489297715200000000000000000000000000000001 < (10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351533) ^ 2 := by norm_num
    have hsplit : m ≤ 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351532 ∨ 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351533 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351532 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10574727661722567063350219192305795274610739722873029027064410422448881379480321569656480996441145916379536351533 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686363 ^ 2 < 14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000001 := by norm_num
    have hhi : 14872707060906857289084508911813048098675809251055070300508818286592035566485075754388082124671571841702793317081960037166525246368924700537538282948117301741317436012998958826217903503076596121600000000000000000000000000000001 < (121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686364) ^ 2 := by norm_num
    have hsplit : m ≤ 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686363 ∨ 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686364 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686363 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 121953708680412246366972638116354683210692919041731538335203296601774788492007266000185472804948064523527708686364 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169946 ^ 2 < 1992942746161518876737324194182948445222558439641379420268181650403332765909000151088003004705990626788174304488982644980314383013435909872030129915047718433336536425741860482713199069412263880294400000000000000000000000000000001 := by norm_num
    have hhi : 1992942746161518876737324194182948445222558439641379420268181650403332765909000151088003004705990626788174304488982644980314383013435909872030129915047718433336536425741860482713199069412263880294400000000000000000000000000000001 < (1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169947) ^ 2 := by norm_num
    have hsplit : m ≤ 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169946 ∨ 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169947 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169946 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1411716241374844733261383376026893350927793956180091378216941282577143578644654477019631090239086591879244668169947 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635390 ^ 2 < 269047270731805048359538766214698040105045389351586221736204522804449923397715020396880405635308734616403531106012657072342441706813847832724067538531441988500432417475151165166281874370655623839744000000000000000000000000000000001 := by norm_num
    have hhi : 269047270731805048359538766214698040105045389351586221736204522804449923397715020396880405635308734616403531106012657072342441706813847832724067538531441988500432417475151165166281874370655623839744000000000000000000000000000000001 < (16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635391) ^ 2 := by norm_num
    have hsplit : m ≤ 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635390 ∨ 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635391 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635390 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 16402660477245910742400301105783541143311316441035185234164439875286353894417922378067569712581067640206608755635391 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305621 ^ 2 < 36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000001 := by norm_num
    have hhi : 36590428819525486576897272205198933454286172951815726156123815101405189582089242773975735166401987907830880230417721361838572072126683305250473185240276110436058808776620558462614334914409164842205184000000000000000000000000000000001 < (191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305622) ^ 2 := by norm_num
    have hsplit : m ≤ 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305621 ∨ 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305622 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305621 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 191286248380602327544317614701311153829489188058551938933232891978200393441706467817780853408389322225233074235305622 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934919 ^ 2 < 5012888748274991661034926292112253883237205694398754483388962668892510972746226260034675717797072343372830591567227826571884373881355612819314826377917827129740056802397016509378163883274055583382110208000000000000000000000000000000001 := by norm_num
    have hhi : 5012888748274991661034926292112253883237205694398754483388962668892510972746226260034675717797072343372830591567227826571884373881355612819314826377917827129740056802397016509378163883274055583382110208000000000000000000000000000000001 < (2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934920) ^ 2 := by norm_num
    have hsplit : m ≤ 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934919 ∨ 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934920 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934919 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2238948134342328096314386925093911468024426305814106970632478024237274821221382019803795248797939114480986183789934920 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046915 ^ 2 < 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000001 := by norm_num
    have hhi : 691778647261948849222819828311491035886734385827028118707676848307166514238979223884785249055995983385450621636277440066920043595627074569065446040152660143904127838730788278294186615891819670506731208704000000000000000000000000000000001 < (26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046916) ^ 2 := by norm_num
    have hsplit : m ≤ 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046915 ∨ 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046916 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046915 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 26301685255168514566877540394174280275650359902111021706369915671965828989969065685640608344396557858026843807441046916 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819744 ^ 2 < 96157231969410890041971956135297253988256079629956908500367081914696145479218112119985149618783441690577636407442564169301886059792163365100096999581219760002673769583579570682891939608962934200435638009856000000000000000000000000000000001 := by norm_num
    have hhi : 96157231969410890041971956135297253988256079629956908500367081914696145479218112119985149618783441690577636407442564169301886059792163365100096999581219760002673769583579570682891939608962934200435638009856000000000000000000000000000000001 < (310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819745) ^ 2 := by norm_num
    have hsplit : m ≤ 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819744 ∨ 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819745 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819744 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 310092295888515892103206668865055255699981302077534368600155843030927279835722383750028506599529595435985925743636819745 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446625 ^ 2 < 13462012475717524605876073858941615558355851148193967190051391468057460367090535696797920946629681836680869097041958983702264048370902871114013579941370766400374327741701139895604871545254810788060989321379840000000000000000000000000000000001 := by norm_num
    have hhi : 13462012475717524605876073858941615558355851148193967190051391468057460367090535696797920946629681836680869097041958983702264048370902871114013579941370766400374327741701139895604871545254810788060989321379840000000000000000000000000000000001 < (3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446626) ^ 2 := by norm_num
    have hsplit : m ≤ 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446625 ∨ 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446626 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446625 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3669061525201986116986042564043201249662887058951344624741587056124025872191594052231344641973375143704409198931927446626 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812860 ^ 2 < 1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000001 := by norm_num
    have hhi : 1898143759076170969428526414110767793728175011895349373797246196996101911759765533248506853474785138972002542682916216702019230820297304827075914771733278062452780211579860725280286887880928321116599494314557440000000000000000000000000000000001 < (43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812861) ^ 2 := by norm_num
    have hsplit : m ≤ 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812860 ∨ 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812861 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812860 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 43567691688637475591797527491957656843625867559506379997327724626650657179733050998683257189962751872145927880822561812861 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310426 ^ 2 < 269536413788816277658850750803729026709400851689139611079208959973446471469886705721287973193419489734024361060974102771686730776482217285444779897586125484868294790044340222989800738079091821598557128192667156480000000000000000000000000000000001 := by norm_num
    have hhi : 269536413788816277658850750803729026709400851689139611079208959973446471469886705721287973193419489734024361060974102771686730776482217285444779897586125484868294790044340222989800738079091821598557128192667156480000000000000000000000000000000001 < (519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310427) ^ 2 := by norm_num
    have hsplit : m ≤ 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310426 ∨ 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310427 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310426 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 519168964585534790669805677866941861724525489636345037042525780604373672243586793289412792839959190577891507749791445310427 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401297 ^ 2 < 38543707171800727705215657364933250819444321791546964384326881276202845420193798918144180166658987031965483631719296696351202501036957071818603525354815944336166154976340651887541505545310130488593669331551403376640000000000000000000000000000000001 := by norm_num
    have hhi : 38543707171800727705215657364933250819444321791546964384326881276202845420193798918144180166658987031965483631719296696351202501036957071818603525354815944336166154976340651887541505545310130488593669331551403376640000000000000000000000000000000001 < (6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401298) ^ 2 := by norm_num
    have hsplit : m ≤ 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401297 ∨ 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401298 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401297 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 6208357848239800658568461517030403541540348669723511459510131092377601583132560440574341633889190923631632023573844103401298 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815564 ^ 2 < 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000001 := by norm_num
    have hhi : 5550293832739304789551054660550388117999982337982762871343070903773209740507907044212761943998894132603029642967578724274573160149321818341878907651093495984407926316593053871805976798524658790357488383743402086236160000000000000000000000000000000001 < (74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815565) ^ 2 := by norm_num
    have hsplit : m ≤ 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815564 ∨ 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815565 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815564 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 74500294178877607902821538204364842498484184036682137514121573108531218997590725286892099606670291083579584282886129240815565 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445013 ^ 2 < 804792605747199194484902925779806277109997439007500616344745281047115412373646521410850481879839649227439298230298915019813108221651663659572441609408556917739149315905992811411866635786075524601835815642793302504243200000000000000000000000000000000001 := by norm_num
    have hhi : 804792605747199194484902925779806277109997439007500616344745281047115412373646521410850481879839649227439298230298915019813108221651663659572441609408556917739149315905992811411866635786075524601835815642793302504243200000000000000000000000000000000001 < (897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445014) ^ 2 := by norm_num
    have hsplit : m ≤ 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445013 ∨ 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445014 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445013 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 897102338502803811794374820046926007295111348643549607832559709145227808897672222303246240972613115479519100334524335032445014 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930336 ^ 2 < 117499720439091082394795827163851716458059626095095089986332811032878850206552392125984170354456588787206137541623641592892713800361142894297576474973649309989915800122274950466132528824767026591868029083847822165619507200000000000000000000000000000000001 := by norm_num
    have hhi : 117499720439091082394795827163851716458059626095095089986332811032878850206552392125984170354456588787206137541623641592892713800361142894297576474973649309989915800122274950466132528824767026591868029083847822165619507200000000000000000000000000000000001 < (10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930337) ^ 2 := by norm_num
    have hsplit : m ≤ 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930336 ∨ 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930337 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930336 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10839728799148578440176054427271218996191720524198523792538121616345218523611891649234883764651374415242858382120983091362930337 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695305 ^ 2 < 17272458904546389112034986593086202319334765035978978227990923221833190980363201642519673042105118551719302218618675314155228928653088005461743741821126448568517622617974417718521481737240752909004600275325629858346067558400000000000000000000000000000000001 := by norm_num
    have hhi : 17272458904546389112034986593086202319334765035978978227990923221833190980363201642519673042105118551719302218618675314155228928653088005461743741821126448568517622617974417718521481737240752909004600275325629858346067558400000000000000000000000000000000001 < (131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695306) ^ 2 := by norm_num
    have hsplit : m ≤ 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695305 ∨ 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695306 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695305 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 131424727142750382474286269190923203841500326384006987785611252350912451307453702011697956519506894801186429400911741017331695306 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638519 ^ 2 < 2556323917872865588581178015776757943261545225324888777742656636831312265093753843092911610231557545654456728355563946494973881440657024808338073789526714388140608147460213822341179297111631430532680840748193219035217998643200000000000000000000000000000000001 := by norm_num
    have hhi : 2556323917872865588581178015776757943261545225324888777742656636831312265093753843092911610231557545654456728355563946494973881440657024808338073789526714388140608147460213822341179297111631430532680840748193219035217998643200000000000000000000000000000000001 < (1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638520) ^ 2 := by norm_num
    have hsplit : m ≤ 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638519 ∨ 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638520 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638519 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1598850811637178857826273172811982862963507742863057186417525409150432264729960649383609813475485299408187547556008689215101638520 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181135 ^ 2 < 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000001 := by norm_num
    have hhi : 380892263763056972698595524350736933545970238573408427883655838887865527498969322620843829924502074302514052524979028027751108334657896696442372994639480443832950613971571859528835715269633083149369445271480789636247481797836800000000000000000000000000000000001 < (19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181136) ^ 2 := by norm_num
    have hsplit : m ≤ 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181135 ∨ 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181136 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181135 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 19516461353510194489901061367198238556022303763746537281997571445472836477676841916847932010513776105098409331863863764475049181136 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hlo : 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508910 ^ 2 < 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000001 := by norm_num
    have hhi : 57133839564458545904789328652610540031895535786011264182548375833179829124845398393126574488675311145377107878746854204162666250198684504466355949195922066574942592095735778929325357290444962472405416790722118445437122269675520000000000000000000000000000000000001 < (239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508911) ^ 2 := by norm_num
    have hsplit : m ≤ 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508910 ∨ 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508911 ≤ m := by omega
    rcases hsplit with hm | hm
    · have hle : m ^ 2 ≤ 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508910 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 239026859504237610909102395888679607568840426470595308508788933821499178187866901887662192081798769842566729270704183990506171508911 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
