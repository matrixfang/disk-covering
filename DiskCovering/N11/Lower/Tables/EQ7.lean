import DiskCovering.N11.Lower.Stress
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
theorem pivot53 (x : ℕ → ℝ) : 0 ≤ 1736903917*(x 53)^2 + 24171430*x 53*x 56 + 84100*(x 56)^2 + (-7113156)*x 56*x 57 + 677206*x 56*x 58 + (-1200742)*x 56*x 59 + 308802*x 56*x 60 + (-3445136)*x 56*x 61 + (-1022270556)*x 53*x 57 + 150416658*(x 57)^2 + (-28640724)*x 57*x 58 + 50782466*x 57*x 59 + (-13059978)*x 57*x 60 + 145703548*x 57*x 61 + 97324896*x 53*x 58 + 1363370*(x 58)^2 + (-4834726)*x 58*x 59 + 1243372*x 58*x 60 + (-13871652)*x 58*x 61 + (-172565398)*x 53*x 59 + 4286198*(x 59)^2 + (-2204602)*x 59*x 60 + 24595634*x 59*x 61 + 44379504*x 53*x 60 + 283490*(x 60)^2 + (-6325380)*x 60*x 61 + (-495119534)*x 53*x 61 + 35284535*(x 61)^2 := by
  linarith only [sq_nonneg (1736903917*x 53 + 12085715*x 56 + (-511135278)*x 57 + 48662448*x 58 + (-86282699)*x 59 + 22189752*x 60 + (-247559767)*x 61), sq_nonneg (x 56), sq_nonneg (x 56+x 57), sq_nonneg (x 56+x 58), sq_nonneg (x 56+x 59), sq_nonneg (x 56+x 60), sq_nonneg (x 56+x 61), sq_nonneg (x 57), sq_nonneg (x 57+x 58), sq_nonneg (x 57+x 59), sq_nonneg (x 57+x 60), sq_nonneg (x 57+x 61), sq_nonneg (x 58), sq_nonneg (x 58+x 59), sq_nonneg (x 58+x 60), sq_nonneg (x 58+x 61), sq_nonneg (x 59), sq_nonneg (x 59+x 60), sq_nonneg (x 59+x 61), sq_nonneg (x 60), sq_nonneg (x 60+x 61), sq_nonneg (x 61)]
theorem pivot56 (x : ℕ → ℝ) : 0 ≤ 459140700*(x 56)^2 + (-719660042)*x 56*x 57 + 281999932*(x 57)^2 + 351723188*x 57*x 58 + 560589464*x 57*x 59 + (-9766460)*x 57*x 60 + 218560692*x 57*x 61 + (-448796434)*x 56*x 58 + 109671310*(x 58)^2 + 349596390*x 58*x 59 + (-6090586)*x 58*x 60 + 136299438*x 58*x 61 + (-715308406)*x 56*x 59 + 278599852*(x 59)^2 + (-9707404)*x 59*x 60 + 217239100*x 59*x 61 + 12461938*x 56*x 60 + 84565*(x 60)^2 + (-3784688)*x 60*x 61 + (-278881980)*x 56*x 61 + 42348221*(x 61)^2 := by
  linarith only [sq_nonneg (459140700*x 56 + (-359830021)*x 57 + (-224398217)*x 58 + (-357654203)*x 59 + 6230969*x 60 + (-139440990)*x 61), sq_nonneg (x 57), sq_nonneg (x 57+x 58), sq_nonneg (x 57+x 59), sq_nonneg (x 57+x 60), sq_nonneg (x 57+x 61), sq_nonneg (x 58), sq_nonneg (x 58+x 59), sq_nonneg (x 58+x 60), sq_nonneg (x 58+x 61), sq_nonneg (x 59), sq_nonneg (x 59+x 60), sq_nonneg (x 59+x 61), sq_nonneg (x 60), sq_nonneg (x 60+x 61), sq_nonneg (x 61)]
theorem pivot57 (x : ℕ → ℝ) : 0 ≤ 787935812*(x 57)^2 + (-356937092)*x 57*x 58 + 40423375*(x 58)^2 + 228258866*x 58*x 59 + (-26348940)*x 58*x 60 + 109422306*x 58*x 61 + (-1007759286)*x 57*x 59 + 322227640*(x 59)^2 + (-74392352)*x 59*x 60 + 308937758*x 59*x 61 + 116330160*x 57*x 60 + 4293724*(x 60)^2 + (-35662066)*x 60*x 61 + (-483097752)*x 57*x 61 + 74049004*(x 61)^2 := by
  linarith only [sq_nonneg (787935812*x 57 + (-178468546)*x 58 + (-503879643)*x 59 + 58165080*x 60 + (-241548876)*x 61), sq_nonneg (x 58), sq_nonneg (x 58+x 59), sq_nonneg (x 58+x 60), sq_nonneg (x 58+x 61), sq_nonneg (x 59), sq_nonneg (x 59+x 60), sq_nonneg (x 59+x 61), sq_nonneg (x 60), sq_nonneg (x 60+x 61), sq_nonneg (x 61)]
theorem pivot58 (x : ℕ → ℝ) : 0 ≤ 672808606*(x 58)^2 + (-263605868)*x 58*x 59 + 25820144*(x 59)^2 + 30095986*x 59*x 60 + 17108096*x 59*x 61 + (-153629642)*x 58*x 60 + 8769981*(x 60)^2 + 9970608*x 60*x 61 + (-87330936)*x 58*x 61 + 2833904*(x 61)^2 := by
  linarith only [sq_nonneg (672808606*x 58 + (-131802934)*x 59 + (-76814821)*x 60 + (-43665468)*x 61), sq_nonneg (x 59), sq_nonneg (x 59+x 60), sq_nonneg (x 59+x 61), sq_nonneg (x 60), sq_nonneg (x 60+x 61), sq_nonneg (x 61)]
theorem pivot59 (x : ℕ → ℝ) : 0 ≤ 558399764*(x 59)^2 + 57234960*x 59*x 60 + 1466621*(x 60)^2 + (-46432522)*x 60*x 61 + (-906016540)*x 59*x 61 + 367508202*(x 61)^2 := by
  linarith only [sq_nonneg (558399764*x 59 + 28617480*x 60 + (-453008270)*x 61), sq_nonneg (x 60), sq_nonneg (x 60+x 61), sq_nonneg (x 61)]
theorem pivot60 (x : ℕ → ℝ) : 0 ≤ 662571967*(x 60)^2 + 300067826*x 60*x 61 + 33973933*(x 61)^2 := by
  linarith only [sq_nonneg (662571967*x 60 + 150033913*x 61), sq_nonneg (x 61)]
theorem pivot61 (x : ℕ → ℝ) : 0 ≤ 179903817*(x 61)^2 := by
  linarith only [sq_nonneg (179903817*x 61)]
end DiskCover.Plantri.Grid
