import DiskCovering.N11.Lower.Perturb
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

noncomputable def rim11 (z : Z) : Fin 9 → P
  | 0 => (z 0, z 1)
  | 1 => (z 2, z 3)
  | 2 => (z 4, z 5)
  | 3 => (z 6, z 7)
  | 4 => (z 8, z 9)
  | 5 => (z 10, z 11)
  | 6 => (1, 0)
  | 7 => (z 12, z 13)
  | _ => (z 14, z 15)
noncomputable def faces11 (z : Z) : ℕ → P
  | 0 => (z 16, z 17)
  | 1 => (z 18, z 19)
  | 2 => (z 20, z 21)
  | 3 => (z 22, z 23)
  | 4 => (z 24, z 25)
  | 5 => (z 26, z 27)
  | 6 => (z 28, z 29)
  | 7 => (z 30, z 31)
  | 8 => ((385883/1000000:ℝ), (295977/1000000:ℝ))
  | 9 => ((385883/1000000:ℝ), (-295977/1000000:ℝ))
  | _ => (z 32, z 33)
noncomputable def centers11 (z : Z) : Fin 11 → P
  | 0 => (z 34, z 35)
  | 1 => (z 36, z 37)
  | 2 => (z 38, z 39)
  | 3 => (z 40, z 41)
  | 4 => (z 42, z 43)
  | 5 => (z 44, z 45)
  | 6 => (z 46, z 47)
  | 7 => (z 48, z 49)
  | 8 => (z 50, z 51)
  | 9 => (z 52, z 53)
  | _ => (z 54, z 55)
noncomputable def wt (z : Z) : Fin 51 → ℝ
  | 0 => z 57
  | 1 => z 58
  | 2 => z 59
  | 3 => z 60
  | 4 => z 61
  | 5 => z 62
  | 6 => z 63
  | 7 => z 64
  | 8 => z 65
  | 9 => z 66
  | 10 => z 67
  | 11 => z 68
  | 12 => z 69
  | 13 => z 70
  | 14 => z 71
  | 15 => z 72
  | 16 => z 73
  | 17 => z 74
  | 18 => z 75
  | 19 => z 76
  | 20 => z 77
  | 21 => z 78
  | 22 => z 79
  | 23 => z 80
  | 24 => z 81
  | 25 => z 82
  | 26 => z 83
  | 27 => z 84
  | 28 => z 85
  | 29 => z 86
  | 30 => z 87
  | 31 => z 88
  | 32 => z 89
  | 33 => z 90
  | 34 => z 91
  | 35 => z 92
  | 36 => z 93
  | 37 => z 94
  | 38 => z 95
  | 39 => z 96
  | 40 => z 97
  | 41 => z 98
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => z 99
  | 49 => z 100
  | _ => z 101
noncomputable def lam (z : Z) : Fin 9 → ℝ
  | 0 => z 102
  | 1 => z 103
  | 2 => z 104
  | 3 => z 105
  | 4 => z 106
  | 5 => z 107
  | 6 => 0
  | 7 => z 108
  | _ => z 109
noncomputable def candidate (z : Z) : Frame11 := ⟨rim11 z,faces11 z,centers11 z⟩
variable {z : Z}
theorem tight0 (hz : z ∈ box) : |z 0 - (-40460868615360/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 0)
  have a : mid 0 = (-4046086861535948803570833814627010268606346494176459239104288649980142217225310597033526:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 0 = -4046086861535948803570833814627010268606346494176459239104288649980142217225310597033526 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight1 (hz : z ∈ box) : |z 1 - (91448991852784/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 1)
  have a : mid 1 = (9144899185278434541815126195156709144554427902209868034805966224107377365355300597009967:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 1 = 9144899185278434541815126195156709144554427902209868034805966224107377365355300597009967 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight2 (hz : z ∈ box) : |z 2 - (-92558380057376/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 2)
  have a : mid 2 = (-9255838005737533796188331512258403062371141619255630782139685986268615811008481515147988:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 2 = -9255838005737533796188331512258403062371141619255630782139685986268615811008481515147988 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight3 (hz : z ∈ box) : |z 3 - (37854276920243/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 3)
  have a : mid 3 = (3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 3 = 3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight4 (hz : z ∈ box) : |z 4 - (-92558380057376/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 4)
  have a : mid 4 = (-9255838005737533796188331512258403062371141619255630782139685986268615811008481515147988:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 4 = -9255838005737533796188331512258403062371141619255630782139685986268615811008481515147988 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight5 (hz : z ∈ box) : |z 5 - (-37854276920244/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 5)
  have a : mid 5 = (-3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 5 = -3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight6 (hz : z ∈ box) : |z 6 - (-40460868615360/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 6)
  have a : mid 6 = (-4046086861535948803570833814627010268606346494176459239104288649980142217225310597033526:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 6 = -4046086861535948803570833814627010268606346494176459239104288649980142217225310597033526 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight7 (hz : z ∈ box) : |z 7 - (-91448991852785/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 7)
  have a : mid 7 = (-9144899185278434541815126195156709144554427902209868034805966224107377365355300597009967:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 7 = -9144899185278434541815126195156709144554427902209868034805966224107377365355300597009967 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight8 (hz : z ∈ box) : |z 8 - (14458441033687/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 8)
  have a : mid 8 = (1445844103368723288201961703878535341625404225933768685186748829112459398921220696114849:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 8 = 1445844103368723288201961703878535341625404225933768685186748829112459398921220696114849 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight9 (hz : z ∈ box) : |z 9 - (-98949247005096/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 9)
  have a : mid 9 = (-9894924700509544181111012207049145910921507807052876117131798149264287266059329504024926:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 9 = -9894924700509544181111012207049145910921507807052876117131798149264287266059329504024926 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight10 (hz : z ∈ box) : |z 10 - (73575383089711/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 10)
  have a : mid 10 = (7357538308971147423434310774059436535762491530313306358641652565478052584916280190197458:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 10 = 7357538308971147423434310774059436535762491530313306358641652565478052584916280190197458 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight11 (hz : z ∈ box) : |z 11 - (-67724906815752/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 11)
  have a : mid 11 = (-6772490681575131439775488679295518913210484485088986514415423082848286725855201673912037:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 11 = -6772490681575131439775488679295518913210484485088986514415423082848286725855201673912037 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight12 (hz : z ∈ box) : |z 12 - (73575383089711/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 12)
  have a : mid 12 = (7357538308971147423434310774059436535762491530313306358641652565478052584916280190197458:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 12 = 7357538308971147423434310774059436535762491530313306358641652565478052584916280190197458 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight13 (hz : z ∈ box) : |z 13 - (67724906815751/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 13)
  have a : mid 13 = (6772490681575131439775488679295518913210484485088986514415423082848286725855201673912037:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 13 = 6772490681575131439775488679295518913210484485088986514415423082848286725855201673912037 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight14 (hz : z ∈ box) : |z 14 - (14458441033687/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 14)
  have a : mid 14 = (1445844103368723288201961703878535341625404225933768685186748829112459398921220696114849:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 14 = 1445844103368723288201961703878535341625404225933768685186748829112459398921220696114849 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight15 (hz : z ∈ box) : |z 15 - (98949247005095/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 15)
  have a : mid 15 = (9894924700509544181111012207049145910921507807052876117131798149264287266059329504024926:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 15 = 9894924700509544181111012207049145910921507807052876117131798149264287266059329504024926 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight16 (hz : z ∈ box) : |z 16 - (-58274959812987/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 16)
  have a : mid 16 = (-5827495981298619585470740759534651644722849906210640057574591994885258517026267612667291:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 16 = -5827495981298619585470740759534651644722849906210640057574591994885258517026267612667291 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight17 (hz : z ∈ box) : |z 17 - (22006579698377/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 17)
  have a : mid 17 = (2200657969837792448809652991843806131849197012869332089065212328083885631139207028432324:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 17 = 2200657969837792448809652991843806131849197012869332089065212328083885631139207028432324 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight18 (hz : z ∈ box) : |z 18 - (-30603953700676/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 18)
  have a : mid 18 = (-3060395370067562525437524941129458460508541240892388741968368545913071717015452634241571:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 18 = -3060395370067562525437524941129458460508541240892388741968368545913071717015452634241571 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight19 (hz : z ∈ box) : |z 19 - (37854276920243/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 19)
  have a : mid 19 = (3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 19 = 3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight20 (hz : z ∈ box) : |z 20 - (-58274959812987/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 20)
  have a : mid 20 = (-5827495981298619585470740759534651644722849906210640057574591994885258517026267612667291:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 20 = -5827495981298619585470740759534651644722849906210640057574591994885258517026267612667291 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight21 (hz : z ∈ box) : |z 21 - (-22006579698378/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 21)
  have a : mid 21 = (-2200657969837792448809652991843806131849197012869332089065212328083885631139207028432324:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 21 = -2200657969837792448809652991843806131849197012869332089065212328083885631139207028432324 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight22 (hz : z ∈ box) : |z 22 - (-6177448370971/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 22)
  have a : mid 22 = (-617744837097034592853243061903258850958054781131468514539194658596784923243096694552829:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 22 = -617744837097034592853243061903258850958054781131468514539194658596784923243096694552829 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight23 (hz : z ∈ box) : |z 23 - (31588135234163/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 23)
  have a : mid 23 = (3158813523416313741762502725592188113908383786875175721355902064431578697416009914475257:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 23 = 3158813523416313741762502725592188113908383786875175721355902064431578697416009914475257 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight24 (hz : z ∈ box) : |z 24 - (-30603953700676/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 24)
  have a : mid 24 = (-3060395370067562525437524941129458460508541240892388741968368545913071717015452634241571:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 24 = -3060395370067562525437524941129458460508541240892388741968368545913071717015452634241571 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight25 (hz : z ∈ box) : |z 25 - (-37854276920244/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 25)
  have a : mid 25 = (-3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 25 = -3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight26 (hz : z ∈ box) : |z 26 - (-6177448370971/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 26)
  have a : mid 26 = (-617744837097034592853243061903258850958054781131468514539194658596784923243096694552829:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 26 = -617744837097034592853243061903258850958054781131468514539194658596784923243096694552829 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight27 (hz : z ∈ box) : |z 27 - (-31588135234164/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 27)
  have a : mid 27 = (-3158813523416313741762502725592188113908383786875175721355902064431578697416009914475257:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 27 = -3158813523416313741762502725592188113908383786875175721355902064431578697416009914475257 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight28 (hz : z ∈ box) : |z 28 - (11636642826656/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 28)
  have a : mid 28 = (1163664282665636189046663883004382525158448630902712303931108686308331376557860321080936:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 28 = 1163664282665636189046663883004382525158448630902712303931108686308331376557860321080936 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight29 (hz : z ∈ box) : |z 29 - (37854276920243/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 29)
  have a : mid 29 = (3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 29 = 3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight30 (hz : z ∈ box) : |z 30 - (11636642826656/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 30)
  have a : mid 30 = (1163664282665636189046663883004382525158448630902712303931108686308331376557860321080936:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 30 = 1163664282665636189046663883004382525158448630902712303931108686308331376557860321080936 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight31 (hz : z ∈ box) : |z 31 - (-37854276920244/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 31)
  have a : mid 31 = (-3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 31 = -3785427692024328351242970477720714898796847102465360224384851831591913036800083654102387 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight32 (hz : z ∈ box) : |z 32 - (52941235204679/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 32)
  have a : mid 32 = (5294123520467951661611467411524593784962629716288235178574432643278861507739248668960922:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 32 = 5294123520467951661611467411524593784962629716288235178574432643278861507739248668960922 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight33 (hz : z ∈ box) : |z 33 - (0/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 33)
  have a : mid 33 = (0:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 33 = 0 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight34 (hz : z ∈ box) : |z 34 - (-61581166879026/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 34)
  have a : mid 34 = (-6158116687902548160812928226693930761439841430074009762054027266090843764011967074694780:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 34 = -6158116687902548160812928226693930761439841430074009762054027266090843764011967074694780 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight35 (hz : z ∈ box) : |z 35 - (59860856618621/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 35)
  have a : mid 35 = (5986085661862120800052623469564521030646044115334692313450064159675798667939290682534710:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 35 = 5986085661862120800052623469564521030646044115334692313450064159675798667939290682534710 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight36 (hz : z ∈ box) : |z 36 - (-89252172991337/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 36)
  have a : mid 36 = (-8925217299133605220846144045099123945654150095392261077660250715063030564022782053120499:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 36 = -8925217299133605220846144045099123945654150095392261077660250715063030564022782053120499 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight37 (hz : z ∈ box) : |z 37 - (0/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 37)
  have a : mid 37 = (0:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 37 = 0 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight38 (hz : z ∈ box) : |z 38 - (-27297746634637/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 38)
  have a : mid 38 = (-2729774663463633950095337473970179343791549717029019037488933274707486470029753172214082:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 38 = -2729774663463633950095337473970179343791549717029019037488933274707486470029753172214082 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight39 (hz : z ∈ box) : |z 39 - (0/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 39)
  have a : mid 39 = (0:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 39 = 0 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight40 (hz : z ∈ box) : |z 40 - (-9483655437010/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 40)
  have a : mid 40 = (-948365543700963168195430529062537967675046304994838219018629929802370170228796156580317:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 40 = -948365543700963168195430529062537967675046304994838219018629929802370170228796156580317 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight41 (hz : z ∈ box) : |z 41 - (69442412154406/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 41)
  have a : mid 41 = (6944241215440642093005473203312903012705230889340535945740753896023491734216093568577643:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 41 = 6944241215440642093005473203312903012705230889340535945740753896023491734216093568577643 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight42 (hz : z ∈ box) : |z 42 - (-61581166879026/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 42)
  have a : mid 42 = (-6158116687902548160812928226693930761439841430074009762054027266090843764011967074694780:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 42 = -6158116687902548160812928226693930761439841430074009762054027266090843764011967074694780 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight43 (hz : z ∈ box) : |z 43 - (-59860856618622/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 43)
  have a : mid 43 = (-5986085661862120800052623469564521030646044115334692313450064159675798667939290682534710:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 43 = -5986085661862120800052623469564521030646044115334692313450064159675798667939290682534710 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight44 (hz : z ∈ box) : |z 44 - (-9483655437010/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 44)
  have a : mid 44 = (-948365543700963168195430529062537967675046304994838219018629929802370170228796156580317:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 44 = -948365543700963168195430529062537967675046304994838219018629929802370170228796156580317 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight45 (hz : z ∈ box) : |z 45 - (-69442412154407/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 45)
  have a : mid 45 = (-6944241215440642093005473203312903012705230889340535945740753896023491734216093568577643:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 45 = -6944241215440642093005473203312903012705230889340535945740753896023491734216093568577643 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight46 (hz : z ∈ box) : |z 46 - (14942849892695/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 46)
  have a : mid 46 = (1494284989269564764388851350163661641875440154766082008410543957513916623543559783108425:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 46 = 1494284989269564764388851350163661641875440154766082008410543957513916623543559783108425 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight47 (hz : z ∈ box) : |z 47 - (0/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 47)
  have a : mid 47 = (0:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 47 = 0 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight48 (hz : z ∈ box) : |z 48 - (35578739297353/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 48)
  have a : mid 48 = (3557873929735322645444056115945455834458899161831319208136487445223160945707877173776103:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 48 = 3557873929735322645444056115945455834458899161831319208136487445223160945707877173776103 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight49 (hz : z ∈ box) : |z 49 - (67361111770932/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 49)
  have a : mid 49 = (6736111177093230439348509481456957797013124020177700395775896084832708568643319589549670:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 49 = 6736111177093230439348509481456957797013124020177700395775896084832708568643319589549670 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight50 (hz : z ∈ box) : |z 50 - (35578739297353/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 50)
  have a : mid 50 = (3557873929735322645444056115945455834458899161831319208136487445223160945707877173776103:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 50 = 3557873929735322645444056115945455834458899161831319208136487445223160945707877173776103 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight51 (hz : z ∈ box) : |z 51 - (-67361111770933/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 51)
  have a : mid 51 = (-6736111177093230439348509481456957797013124020177700395775896084832708568643319589549670:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 51 = -6736111177093230439348509481456957797013124020177700395775896084832708568643319589549670 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight52 (hz : z ∈ box) : |z 52 - (76470617602339/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 52)
  have a : mid 52 = (7647061760233975830805733705762296892481314858144117589287216321639430753869624334480461:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 52 = 7647061760233975830805733705762296892481314858144117589287216321639430753869624334480461 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight53 (hz : z ∈ box) : |z 53 - (-29836981253181/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 53)
  have a : mid 53 = (-2983698125318088889636692152649587114322690290027593088218359000056253266432015865137213:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 53 = -2983698125318088889636692152649587114322690290027593088218359000056253266432015865137213 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight54 (hz : z ∈ box) : |z 54 - (76470617602339/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 54)
  have a : mid 54 = (7647061760233975830805733705762296892481314858144117589287216321639430753869624334480461:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 54 = 7647061760233975830805733705762296892481314858144117589287216321639430753869624334480461 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight55 (hz : z ∈ box) : |z 55 - (29836981253180/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 55)
  have a : mid 55 = (2983698125318088889636692152649587114322690290027593088218359000056253266432015865137213:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 55 = 2983698125318088889636692152649587114322690290027593088218359000056253266432015865137213 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight56 (hz : z ∈ box) : |z 56 - (14438772863179/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 56)
  have a : mid 56 = (1443877286317991431326342415014707733907928813731085463236241780571050056130439355734111:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 56 = 1443877286317991431326342415014707733907928813731085463236241780571050056130439355734111 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight57 (hz : z ∈ box) : |z 57 - (3011217631475/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 57)
  have a : mid 57 = (301121763147585056669126204072916830137325087902788252113129664726505766276253534736746:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 57 = 301121763147585056669126204072916830137325087902788252113129664726505766276253534736746 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight58 (hz : z ∈ box) : |z 58 - (4975492202837/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 58)
  have a : mid 58 = (497549220283732147703215790503785935261210476266449837675436149305830104784543104886142:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 58 = 497549220283732147703215790503785935261210476266449837675436149305830104784543104886142 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight59 (hz : z ∈ box) : |z 59 - (2749398761844/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 59)
  have a : mid 59 = (274939876184496148314642069648416858317676934352207401478062713724884495699044009626456:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 59 = 274939876184496148314642069648416858317676934352207401478062713724884495699044009626456 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight60 (hz : z ∈ box) : |z 60 - (2894225039357/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 60)
  have a : mid 60 = (289422503935781205118051962757571033949726620793783485497372182955212134855619505496447:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 60 = 289422503935781205118051962757571033949726620793783485497372182955212134855619505496447 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight61 (hz : z ∈ box) : |z 61 - (2894225039357/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 61)
  have a : mid 61 = (289422503935781205118051962757571033949726620793783485497372182955212134855619505496447:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 61 = 289422503935781205118051962757571033949726620793783485497372182955212134855619505496447 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight62 (hz : z ∈ box) : |z 62 - (2749398761844/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 62)
  have a : mid 62 = (274939876184496148314642069648416858317676934352207401478062713724884495699044009626456:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 62 = 274939876184496148314642069648416858317676934352207401478062713724884495699044009626456 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight63 (hz : z ∈ box) : |z 63 - (4975492202837/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 63)
  have a : mid 63 = (497549220283732147703215790503785935261210476266449837675436149305830104784543104886142:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 63 = 497549220283732147703215790503785935261210476266449837675436149305830104784543104886142 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight64 (hz : z ∈ box) : |z 64 - (3011217631475/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 64)
  have a : mid 64 = (301121763147585056669126204072916830137325087902788252113129664726505766276253534736746:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 64 = 301121763147585056669126204072916830137325087902788252113129664726505766276253534736746 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight65 (hz : z ∈ box) : |z 65 - (2641124687966/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 65)
  have a : mid 65 = (264112468796675986088080385701957605369997060767063025719154094055535887860891406938889:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 65 = 264112468796675986088080385701957605369997060767063025719154094055535887860891406938889 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight66 (hz : z ∈ box) : |z 66 - (3462552012021/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 66)
  have a : mid 66 = (346255201202105670263922363828472145085473215112322417880576162585842811914316237227326:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 66 = 346255201202105670263922363828472145085473215112322417880576162585842811914316237227326 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight67 (hz : z ∈ box) : |z 67 - (2795253131127/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 67)
  have a : mid 67 = (279525313112726971197707851660481562886501077708906010839410317970396208174850387336334:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 67 = 279525313112726971197707851660481562886501077708906010839410317970396208174850387336334 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight68 (hz : z ∈ box) : |z 68 - (3275090752469/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 68)
  have a : mid 68 = (327509075246926816768116733304311870515493920072002971014375327357533984675562970334983:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 68 = 327509075246926816768116733304311870515493920072002971014375327357533984675562970334983 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight69 (hz : z ∈ box) : |z 69 - (1946724247717/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 69)
  have a : mid 69 = (194672424771707516182731064534964789112754330371021064760778422728566461575361308194861:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 69 = 194672424771707516182731064534964789112754330371021064760778422728566461575361308194861 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight70 (hz : z ∈ box) : |z 70 - (1946724247717/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 70)
  have a : mid 70 = (194672424771707516182731064534964789112754330371021064760778422728566461575361308194861:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 70 = 194672424771707516182731064534964789112754330371021064760778422728566461575361308194861 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight71 (hz : z ∈ box) : |z 71 - (3275090752469/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 71)
  have a : mid 71 = (327509075246926816768116733304311870515493920072002971014375327357533984675562970334983:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 71 = 327509075246926816768116733304311870515493920072002971014375327357533984675562970334983 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight72 (hz : z ∈ box) : |z 72 - (2795253131127/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 72)
  have a : mid 72 = (279525313112726971197707851660481562886501077708906010839410317970396208174850387336334:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 72 = 279525313112726971197707851660481562886501077708906010839410317970396208174850387336334 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight73 (hz : z ∈ box) : |z 73 - (3462552012021/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 73)
  have a : mid 73 = (346255201202105670263922363828472145085473215112322417880576162585842811914316237227326:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 73 = 346255201202105670263922363828472145085473215112322417880576162585842811914316237227326 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight74 (hz : z ∈ box) : |z 74 - (2641124687966/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 74)
  have a : mid 74 = (264112468796675986088080385701957605369997060767063025719154094055535887860891406938889:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 74 = 264112468796675986088080385701957605369997060767063025719154094055535887860891406938889 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight75 (hz : z ∈ box) : |z 75 - (363757745399/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 75)
  have a : mid 75 = (36375774539945510179085341787312994507815530548377774604390738964326463676007166309775:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 75 = 36375774539945510179085341787312994507815530548377774604390738964326463676007166309775 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight76 (hz : z ∈ box) : |z 76 - (293444137838/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 76)
  have a : mid 76 = (29344413783886094667330907007753949163302988902558848468685724649951396669652919557659:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 76 = 29344413783886094667330907007753949163302988902558848468685724649951396669652919557659 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight77 (hz : z ∈ box) : |z 77 - (332268108905/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 77)
  have a : mid 77 = (33226810890565602227731916715605098927375302397598984205088161895419265280087973927509:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 77 = 33226810890565602227731916715605098927375302397598984205088161895419265280087973927509 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight78 (hz : z ∈ box) : |z 78 - (802349551118/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 78)
  have a : mid 78 = (80234955111875266427999482883558620791323976037161809508310925695731282796430877286022:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 78 = 80234955111875266427999482883558620791323976037161809508310925695731282796430877286022 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight79 (hz : z ∈ box) : |z 79 - (1281104463478/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 79)
  have a : mid 79 = (128110446347860948580977043963049703633606472210749002128945228446027567574279137456391:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 79 = 128110446347860948580977043963049703633606472210749002128945228446027567574279137456391 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight80 (hz : z ∈ box) : |z 80 - (976262560389/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 80)
  have a : mid 80 = (97626256038926306886190876280662497106861402015189784009576399597360923242767555610492:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 80 = 97626256038926306886190876280662497106861402015189784009576399597360923242767555610492 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight81 (hz : z ∈ box) : |z 81 - (293444137838/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 81)
  have a : mid 81 = (29344413783886094667330907007753949163302988902558848468685724649951396669652919557659:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 81 = 29344413783886094667330907007753949163302988902558848468685724649951396669652919557659 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight82 (hz : z ∈ box) : |z 82 - (363757745399/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 82)
  have a : mid 82 = (36375774539945510179085341787312994507815530548377774604390738964326463676007166309775:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 82 = 36375774539945510179085341787312994507815530548377774604390738964326463676007166309775 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight83 (hz : z ∈ box) : |z 83 - (332268108905/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 83)
  have a : mid 83 = (33226810890565602227731916715605098927375302397598984205088161895419265280087973927509:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 83 = 33226810890565602227731916715605098927375302397598984205088161895419265280087973927509 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight84 (hz : z ∈ box) : |z 84 - (687885014219/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 84)
  have a : mid 84 = (68788501421964945945225313184940528128266825519475778721329510362371942015017930060630:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 84 = 68788501421964945945225313184940528128266825519475778721329510362371942015017930060630 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight85 (hz : z ∈ box) : |z 85 - (894603657628/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 85)
  have a : mid 85 = (89460365762896588927847791964413289846583695928965333194653434851277881175872803384669:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 85 = 89460365762896588927847791964413289846583695928965333194653434851277881175872803384669 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight86 (hz : z ∈ box) : |z 86 - (1320534170503/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 86)
  have a : mid 86 = (132053417050355348157095623213307764391987760696661053846599797632605624917157006269906:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 86 = 132053417050355348157095623213307764391987760696661053846599797632605624917157006269906 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight87 (hz : z ∈ box) : |z 87 - (1281104463478/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 87)
  have a : mid 87 = (128110446347860948580977043963049703633606472210749002128945228446027567574279137456391:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 87 = 128110446347860948580977043963049703633606472210749002128945228446027567574279137456391 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight88 (hz : z ∈ box) : |z 88 - (802349551118/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 88)
  have a : mid 88 = (80234955111875266427999482883558620791323976037161809508310925695731282796430877286022:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 88 = 80234955111875266427999482883558620791323976037161809508310925695731282796430877286022 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight89 (hz : z ∈ box) : |z 89 - (976262560389/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 89)
  have a : mid 89 = (97626256038926306886190876280662497106861402015189784009576399597360923242767555610492:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 89 = 97626256038926306886190876280662497106861402015189784009576399597360923242767555610492 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight90 (hz : z ∈ box) : |z 90 - (687885014219/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 90)
  have a : mid 90 = (68788501421964945945225313184940528128266825519475778721329510362371942015017930060630:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 90 = 68788501421964945945225313184940528128266825519475778721329510362371942015017930060630 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight91 (hz : z ∈ box) : |z 91 - (1320534170503/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 91)
  have a : mid 91 = (132053417050355348157095623213307764391987760696661053846599797632605624917157006269906:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 91 = 132053417050355348157095623213307764391987760696661053846599797632605624917157006269906 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight92 (hz : z ∈ box) : |z 92 - (894603657628/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 92)
  have a : mid 92 = (89460365762896588927847791964413289846583695928965333194653434851277881175872803384669:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 92 = 89460365762896588927847791964413289846583695928965333194653434851277881175872803384669 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight93 (hz : z ∈ box) : |z 93 - (4141945548751/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 93)
  have a : mid 93 = (414194554875180589018620516080563305316323412183355035110320842947040774623197594992715:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 93 = 414194554875180589018620516080563305316323412183355035110320842947040774623197594992715 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight94 (hz : z ∈ box) : |z 94 - (5691721497714/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 94)
  have a : mid 94 = (569172149771416636322188474946319930750474112888229580166560408846243150669850213334868:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 94 = 569172149771416636322188474946319930750474112888229580166560408846243150669850213334868 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight95 (hz : z ∈ box) : |z 95 - (2867798800822/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 95)
  have a : mid 95 = (286779880082210303894955396893019143242438824878964796647069966809640163568913177678020:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 95 = 286779880082210303894955396893019143242438824878964796647069966809640163568913177678020 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight96 (hz : z ∈ box) : |z 96 - (4141945548751/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 96)
  have a : mid 96 = (414194554875180589018620516080563305316323412183355035110320842947040774623197594992715:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 96 = 414194554875180589018620516080563305316323412183355035110320842947040774623197594992715 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight97 (hz : z ∈ box) : |z 97 - (2867798800822/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 97)
  have a : mid 97 = (286779880082210303894955396893019143242438824878964796647069966809640163568913177678020:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 97 = 286779880082210303894955396893019143242438824878964796647069966809640163568913177678020 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight98 (hz : z ∈ box) : |z 98 - (5691721497714/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 98)
  have a : mid 98 = (569172149771416636322188474946319930750474112888229580166560408846243150669850213334868:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 98 = 569172149771416636322188474946319930750474112888229580166560408846243150669850213334868 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight99 (hz : z ∈ box) : |z 99 - (1984942549580/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 99)
  have a : mid 99 = (198494254958075456882966021684900543256827823486028970166688279626086443932251579658231:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 99 = 198494254958075456882966021684900543256827823486028970166688279626086443932251579658231 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight100 (hz : z ∈ box) : |z 100 - (1602775001621/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 100)
  have a : mid 100 = (160277500162140612017673878224164271929067060703153267326829684078652486008197389524043:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 100 = 160277500162140612017673878224164271929067060703153267326829684078652486008197389524043 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight101 (hz : z ∈ box) : |z 101 - (1602775001621/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 101)
  have a : mid 101 = (160277500162140612017673878224164271929067060703153267326829684078652486008197389524043:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 101 = 160277500162140612017673878224164271929067060703153267326829684078652486008197389524043 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight102 (hz : z ∈ box) : |z 102 - (2237447470086/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 102)
  have a : mid 102 = (223744747008627865501588916621547393036651849775934308103609220388133641568712853719866:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 102 = 223744747008627865501588916621547393036651849775934308103609220388133641568712853719866 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight103 (hz : z ∈ box) : |z 103 - (1066841355508/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 103)
  have a : mid 103 = (106684135550844816944907218888751993364576237375990286915214624613753829815033447932507:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 103 = 106684135550844816944907218888751993364576237375990286915214624613753829815033447932507 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight104 (hz : z ∈ box) : |z 104 - (1066841355508/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 104)
  have a : mid 104 = (106684135550844816944907218888751993364576237375990286915214624613753829815033447932507:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 104 = 106684135550844816944907218888751993364576237375990286915214624613753829815033447932507 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight105 (hz : z ∈ box) : |z 105 - (2237447470086/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 105)
  have a : mid 105 = (223744747008627865501588916621547393036651849775934308103609220388133641568712853719866:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 105 = 223744747008627865501588916621547393036651849775934308103609220388133641568712853719866 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight106 (hz : z ∈ box) : |z 106 - (1875680308965/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 106)
  have a : mid 106 = (187568030896536094770112199602054354300238082915338209125812905381645705300703055355405:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 106 = 187568030896536094770112199602054354300238082915338209125812905381645705300703055355405 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight107 (hz : z ∈ box) : |z 107 - (1581365104556/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 107)
  have a : mid 107 = (158136510455654414186478893540690758630493352015971476391938091581642885061211012525338:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 107 = 158136510455654414186478893540690758630493352015971476391938091581642885061211012525338 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight108 (hz : z ∈ box) : |z 108 - (1581365104556/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 108)
  have a : mid 108 = (158136510455654414186478893540690758630493352015971476391938091581642885061211012525338:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 108 = 158136510455654414186478893540690758630493352015971476391938091581642885061211012525338 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem tight109 (hz : z ∈ box) : |z 109 - (1875680308965/10^14)| ≤ 1/10^14 := by
  have h := abs_le.mp (hz 109)
  have a : mid 109 = (187568030896536094770112199602054354300238082915338209125812905381645705300703055355405:ℝ)/10^88 := by
    unfold mid
    rw [show numerator 109 = 187568030896536094770112199602054354300238082915338209125812905381645705300703055355405 by rfl]
    norm_num
  rw [a] at h
  rw [abs_le]
  constructor <;> linarith only [h]
theorem unfold51 (f : Fin 51 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31 + f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39 + f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47 + f 48 + f 49 + f 50 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  rfl
theorem unfold9 (f : Fin 9 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  rfl
end DiskCover.Plantri.Grid
