import DiskCovering.N11.Exact.Frame
namespace DiskCover.Plantri.Grid
open FixedRim.Eleven Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 120000000
set_option maxRecDepth 20000
open Cover11 Finset

theorem equilibrium {z : Z} (h : Root z) (Y : Frame11) (fix : Y.rim 6 = (candidate z).rim 6) :
    (∑ i, wt z i*loss ((candidate z).vec i) (Y.vec i)) =
    ∑ j, lam z j*loss ((candidate z).rim j) (Y.rim j) := by
  have zero : delta (candidate z) Y 6 = 0 := by
    change Y.rim 6-(candidate z).rim 6 = 0
    rw [fix,sub_self]
  let t := delta (candidate z) Y
  have e0 : (1) * z 0 * z 57 + (-1) * z 34 * z 57 + (1) * z 0 * z 58 + (-1) * z 40 * z 58 + (-1) * z 0 * z 102 = 0 := congrFun h.2 53
  have m0 := congrArg (fun q : ℝ => q*(t 0).1) e0
  have e1 : (1) * z 1 * z 57 + (-1) * z 35 * z 57 + (1) * z 1 * z 58 + (-1) * z 41 * z 58 + (-1) * z 1 * z 102 = 0 := congrFun h.2 54
  have m1 := congrArg (fun q : ℝ => q*(t 0).2) e1
  have e2 : (1) * z 2 * z 59 + (-1) * z 36 * z 59 + (1) * z 2 * z 60 + (-1) * z 34 * z 60 + (-1) * z 2 * z 103 = 0 := congrFun h.2 55
  have m2 := congrArg (fun q : ℝ => q*(t 1).1) e2
  have e3 : (1) * z 3 * z 59 + (-1) * z 37 * z 59 + (1) * z 3 * z 60 + (-1) * z 35 * z 60 + (-1) * z 3 * z 103 = 0 := congrFun h.2 56
  have m3 := congrArg (fun q : ℝ => q*(t 1).2) e3
  have e4 : (1) * z 4 * z 61 + (-1) * z 42 * z 61 + (1) * z 4 * z 62 + (-1) * z 36 * z 62 + (-1) * z 4 * z 104 = 0 := congrFun h.2 57
  have m4 := congrArg (fun q : ℝ => q*(t 2).1) e4
  have e5 : (1) * z 5 * z 61 + (-1) * z 43 * z 61 + (1) * z 5 * z 62 + (-1) * z 37 * z 62 + (-1) * z 5 * z 104 = 0 := congrFun h.2 58
  have m5 := congrArg (fun q : ℝ => q*(t 2).2) e5
  have e6 : (1) * z 6 * z 63 + (-1) * z 44 * z 63 + (1) * z 6 * z 64 + (-1) * z 42 * z 64 + (-1) * z 6 * z 105 = 0 := congrFun h.2 59
  have m6 := congrArg (fun q : ℝ => q*(t 3).1) e6
  have e7 : (1) * z 7 * z 63 + (-1) * z 45 * z 63 + (1) * z 7 * z 64 + (-1) * z 43 * z 64 + (-1) * z 7 * z 105 = 0 := congrFun h.2 60
  have m7 := congrArg (fun q : ℝ => q*(t 3).2) e7
  have e8 : (1) * z 8 * z 65 + (-1) * z 50 * z 65 + (1) * z 8 * z 66 + (-1) * z 44 * z 66 + (-1) * z 8 * z 106 = 0 := congrFun h.2 61
  have m8 := congrArg (fun q : ℝ => q*(t 4).1) e8
  have e9 : (1) * z 9 * z 65 + (-1) * z 51 * z 65 + (1) * z 9 * z 66 + (-1) * z 45 * z 66 + (-1) * z 9 * z 106 = 0 := congrFun h.2 62
  have m9 := congrArg (fun q : ℝ => q*(t 4).2) e9
  have e10 : (1) * z 10 * z 67 + (-1) * z 52 * z 67 + (1) * z 10 * z 68 + (-1) * z 50 * z 68 + (-1) * z 10 * z 107 = 0 := congrFun h.2 63
  have m10 := congrArg (fun q : ℝ => q*(t 5).1) e10
  have e11 : (1) * z 11 * z 67 + (-1) * z 53 * z 67 + (1) * z 11 * z 68 + (-1) * z 51 * z 68 + (-1) * z 11 * z 107 = 0 := congrFun h.2 64
  have m11 := congrArg (fun q : ℝ => q*(t 5).2) e11
  have e12 : (1) * z 12 * z 71 + (-1) * z 48 * z 71 + (1) * z 12 * z 72 + (-1) * z 54 * z 72 + (-1) * z 12 * z 108 = 0 := congrFun h.2 65
  have m12 := congrArg (fun q : ℝ => q*(t 7).1) e12
  have e13 : (1) * z 13 * z 71 + (-1) * z 49 * z 71 + (1) * z 13 * z 72 + (-1) * z 55 * z 72 + (-1) * z 13 * z 108 = 0 := congrFun h.2 66
  have m13 := congrArg (fun q : ℝ => q*(t 7).2) e13
  have e14 : (1) * z 14 * z 73 + (-1) * z 40 * z 73 + (1) * z 14 * z 74 + (-1) * z 48 * z 74 + (-1) * z 14 * z 109 = 0 := congrFun h.2 67
  have m14 := congrArg (fun q : ℝ => q*(t 8).1) e14
  have e15 : (1) * z 15 * z 73 + (-1) * z 41 * z 73 + (1) * z 15 * z 74 + (-1) * z 49 * z 74 + (-1) * z 15 * z 109 = 0 := congrFun h.2 68
  have m15 := congrArg (fun q : ℝ => q*(t 8).2) e15
  have e16 : (1) * z 16 * z 75 + (-1) * z 34 * z 75 + (1) * z 16 * z 76 + (-1) * z 36 * z 76 + (1) * z 16 * z 77 + (-1) * z 38 * z 77 = 0 := congrFun h.2 69
  have m16 := congrArg (fun q : ℝ => q*(t 9).1) e16
  have e17 : (1) * z 17 * z 75 + (-1) * z 35 * z 75 + (1) * z 17 * z 76 + (-1) * z 37 * z 76 + (1) * z 17 * z 77 + (-1) * z 39 * z 77 = 0 := congrFun h.2 70
  have m17 := congrArg (fun q : ℝ => q*(t 9).2) e17
  have e18 : (1) * z 18 * z 78 + (-1) * z 34 * z 78 + (1) * z 18 * z 79 + (-1) * z 38 * z 79 + (1) * z 18 * z 80 + (-1) * z 40 * z 80 = 0 := congrFun h.2 71
  have m18 := congrArg (fun q : ℝ => q*(t 10).1) e18
  have e19 : (1) * z 19 * z 78 + (-1) * z 35 * z 78 + (1) * z 19 * z 79 + (-1) * z 39 * z 79 + (1) * z 19 * z 80 + (-1) * z 41 * z 80 = 0 := congrFun h.2 72
  have m19 := congrArg (fun q : ℝ => q*(t 10).2) e19
  have e20 : (1) * z 20 * z 81 + (-1) * z 36 * z 81 + (1) * z 20 * z 82 + (-1) * z 42 * z 82 + (1) * z 20 * z 83 + (-1) * z 38 * z 83 = 0 := congrFun h.2 73
  have m20 := congrArg (fun q : ℝ => q*(t 11).1) e20
  have e21 : (1) * z 21 * z 81 + (-1) * z 37 * z 81 + (1) * z 21 * z 82 + (-1) * z 43 * z 82 + (1) * z 21 * z 83 + (-1) * z 39 * z 83 = 0 := congrFun h.2 74
  have m21 := congrArg (fun q : ℝ => q*(t 11).2) e21
  have e22 : (1) * z 22 * z 84 + (-1) * z 38 * z 84 + (1) * z 22 * z 85 + (-1) * z 46 * z 85 + (1) * z 22 * z 86 + (-1) * z 40 * z 86 = 0 := congrFun h.2 75
  have m22 := congrArg (fun q : ℝ => q*(t 12).1) e22
  have e23 : (1) * z 23 * z 84 + (-1) * z 39 * z 84 + (1) * z 23 * z 85 + (-1) * z 47 * z 85 + (1) * z 23 * z 86 + (-1) * z 41 * z 86 = 0 := congrFun h.2 76
  have m23 := congrArg (fun q : ℝ => q*(t 12).2) e23
  have e24 : (1) * z 24 * z 87 + (-1) * z 38 * z 87 + (1) * z 24 * z 88 + (-1) * z 42 * z 88 + (1) * z 24 * z 89 + (-1) * z 44 * z 89 = 0 := congrFun h.2 77
  have m24 := congrArg (fun q : ℝ => q*(t 13).1) e24
  have e25 : (1) * z 25 * z 87 + (-1) * z 39 * z 87 + (1) * z 25 * z 88 + (-1) * z 43 * z 88 + (1) * z 25 * z 89 + (-1) * z 45 * z 89 = 0 := congrFun h.2 78
  have m25 := congrArg (fun q : ℝ => q*(t 13).2) e25
  have e26 : (1) * z 26 * z 90 + (-1) * z 38 * z 90 + (1) * z 26 * z 91 + (-1) * z 44 * z 91 + (1) * z 26 * z 92 + (-1) * z 46 * z 92 = 0 := congrFun h.2 79
  have m26 := congrArg (fun q : ℝ => q*(t 14).1) e26
  have e27 : (1) * z 27 * z 90 + (-1) * z 39 * z 90 + (1) * z 27 * z 91 + (-1) * z 45 * z 91 + (1) * z 27 * z 92 + (-1) * z 47 * z 92 = 0 := congrFun h.2 80
  have m27 := congrArg (fun q : ℝ => q*(t 14).2) e27
  have e28 : (1) * z 28 * z 93 + (-1) * z 40 * z 93 + (1) * z 28 * z 94 + (-1) * z 46 * z 94 + (1) * z 28 * z 95 + (-1) * z 48 * z 95 = 0 := congrFun h.2 81
  have m28 := congrArg (fun q : ℝ => q*(t 15).1) e28
  have e29 : (1) * z 29 * z 93 + (-1) * z 41 * z 93 + (1) * z 29 * z 94 + (-1) * z 47 * z 94 + (1) * z 29 * z 95 + (-1) * z 49 * z 95 = 0 := congrFun h.2 82
  have m29 := congrArg (fun q : ℝ => q*(t 15).2) e29
  have e30 : (1) * z 30 * z 96 + (-1) * z 44 * z 96 + (1) * z 30 * z 97 + (-1) * z 50 * z 97 + (1) * z 30 * z 98 + (-1) * z 46 * z 98 = 0 := congrFun h.2 83
  have m30 := congrArg (fun q : ℝ => q*(t 16).1) e30
  have e31 : (1) * z 31 * z 96 + (-1) * z 45 * z 96 + (1) * z 31 * z 97 + (-1) * z 51 * z 97 + (1) * z 31 * z 98 + (-1) * z 47 * z 98 = 0 := congrFun h.2 84
  have m31 := congrArg (fun q : ℝ => q*(t 16).2) e31
  have e32 : (1) * z 32 * z 99 + (-1) * z 46 * z 99 + (1) * z 32 * z 100 + (-1) * z 52 * z 100 + (1) * z 32 * z 101 + (-1) * z 54 * z 101 = 0 := congrFun h.2 85
  have m32 := congrArg (fun q : ℝ => q*(t 19).1) e32
  have e33 : (1) * z 33 * z 99 + (-1) * z 47 * z 99 + (1) * z 33 * z 100 + (-1) * z 53 * z 100 + (1) * z 33 * z 101 + (-1) * z 55 * z 101 = 0 := congrFun h.2 86
  have m33 := congrArg (fun q : ℝ => q*(t 19).2) e33
  have e34 : (1) * z 34 * z 57 + (-1) * z 0 * z 57 + (1) * z 34 * z 60 + (-1) * z 2 * z 60 + (1) * z 34 * z 75 + (-1) * z 16 * z 75 + (1) * z 34 * z 78 + (-1) * z 18 * z 78 = 0 := congrFun h.2 87
  have m34 := congrArg (fun q : ℝ => q*(t 20).1) e34
  have e35 : (1) * z 35 * z 57 + (-1) * z 1 * z 57 + (1) * z 35 * z 60 + (-1) * z 3 * z 60 + (1) * z 35 * z 75 + (-1) * z 17 * z 75 + (1) * z 35 * z 78 + (-1) * z 19 * z 78 = 0 := congrFun h.2 88
  have m35 := congrArg (fun q : ℝ => q*(t 20).2) e35
  have e36 : (1) * z 36 * z 59 + (-1) * z 2 * z 59 + (1) * z 36 * z 62 + (-1) * z 4 * z 62 + (1) * z 36 * z 76 + (-1) * z 16 * z 76 + (1) * z 36 * z 81 + (-1) * z 20 * z 81 = 0 := congrFun h.2 89
  have m36 := congrArg (fun q : ℝ => q*(t 21).1) e36
  have e37 : (1) * z 37 * z 59 + (-1) * z 3 * z 59 + (1) * z 37 * z 62 + (-1) * z 5 * z 62 + (1) * z 37 * z 76 + (-1) * z 17 * z 76 + (1) * z 37 * z 81 + (-1) * z 21 * z 81 = 0 := congrFun h.2 90
  have m37 := congrArg (fun q : ℝ => q*(t 21).2) e37
  have e38 : (1) * z 38 * z 77 + (-1) * z 16 * z 77 + (1) * z 38 * z 79 + (-1) * z 18 * z 79 + (1) * z 38 * z 83 + (-1) * z 20 * z 83 + (1) * z 38 * z 84 + (-1) * z 22 * z 84 + (1) * z 38 * z 87 + (-1) * z 24 * z 87 + (1) * z 38 * z 90 + (-1) * z 26 * z 90 = 0 := congrFun h.2 91
  have m38 := congrArg (fun q : ℝ => q*(t 22).1) e38
  have e39 : (1) * z 39 * z 77 + (-1) * z 17 * z 77 + (1) * z 39 * z 79 + (-1) * z 19 * z 79 + (1) * z 39 * z 83 + (-1) * z 21 * z 83 + (1) * z 39 * z 84 + (-1) * z 23 * z 84 + (1) * z 39 * z 87 + (-1) * z 25 * z 87 + (1) * z 39 * z 90 + (-1) * z 27 * z 90 = 0 := congrFun h.2 92
  have m39 := congrArg (fun q : ℝ => q*(t 22).2) e39
  have e40 : (1) * z 40 * z 58 + (-1) * z 0 * z 58 + (1) * z 40 * z 73 + (-1) * z 14 * z 73 + (1) * z 40 * z 80 + (-1) * z 18 * z 80 + (1) * z 40 * z 86 + (-1) * z 22 * z 86 + (1) * z 40 * z 93 + (-1) * z 28 * z 93 = 0 := congrFun h.2 93
  have m40 := congrArg (fun q : ℝ => q*(t 23).1) e40
  have e41 : (1) * z 41 * z 58 + (-1) * z 1 * z 58 + (1) * z 41 * z 73 + (-1) * z 15 * z 73 + (1) * z 41 * z 80 + (-1) * z 19 * z 80 + (1) * z 41 * z 86 + (-1) * z 23 * z 86 + (1) * z 41 * z 93 + (-1) * z 29 * z 93 = 0 := congrFun h.2 94
  have m41 := congrArg (fun q : ℝ => q*(t 23).2) e41
  have e42 : (1) * z 42 * z 61 + (-1) * z 4 * z 61 + (1) * z 42 * z 64 + (-1) * z 6 * z 64 + (1) * z 42 * z 82 + (-1) * z 20 * z 82 + (1) * z 42 * z 88 + (-1) * z 24 * z 88 = 0 := congrFun h.2 95
  have m42 := congrArg (fun q : ℝ => q*(t 24).1) e42
  have e43 : (1) * z 43 * z 61 + (-1) * z 5 * z 61 + (1) * z 43 * z 64 + (-1) * z 7 * z 64 + (1) * z 43 * z 82 + (-1) * z 21 * z 82 + (1) * z 43 * z 88 + (-1) * z 25 * z 88 = 0 := congrFun h.2 96
  have m43 := congrArg (fun q : ℝ => q*(t 24).2) e43
  have e44 : (1) * z 44 * z 63 + (-1) * z 6 * z 63 + (1) * z 44 * z 66 + (-1) * z 8 * z 66 + (1) * z 44 * z 89 + (-1) * z 24 * z 89 + (1) * z 44 * z 91 + (-1) * z 26 * z 91 + (1) * z 44 * z 96 + (-1) * z 30 * z 96 = 0 := congrFun h.2 97
  have m44 := congrArg (fun q : ℝ => q*(t 25).1) e44
  have e45 : (1) * z 45 * z 63 + (-1) * z 7 * z 63 + (1) * z 45 * z 66 + (-1) * z 9 * z 66 + (1) * z 45 * z 89 + (-1) * z 25 * z 89 + (1) * z 45 * z 91 + (-1) * z 27 * z 91 + (1) * z 45 * z 96 + (-1) * z 31 * z 96 = 0 := congrFun h.2 98
  have m45 := congrArg (fun q : ℝ => q*(t 25).2) e45
  have e46 : (1) * z 46 * z 85 + (-1) * z 22 * z 85 + (1) * z 46 * z 92 + (-1) * z 26 * z 92 + (1) * z 46 * z 94 + (-1) * z 28 * z 94 + (1) * z 46 * z 98 + (-1) * z 30 * z 98 + (1) * z 46 * z 99 + (-1) * z 32 * z 99 = 0 := congrFun h.2 99
  have m46 := congrArg (fun q : ℝ => q*(t 26).1) e46
  have e47 : (1) * z 47 * z 85 + (-1) * z 23 * z 85 + (1) * z 47 * z 92 + (-1) * z 27 * z 92 + (1) * z 47 * z 94 + (-1) * z 29 * z 94 + (1) * z 47 * z 98 + (-1) * z 31 * z 98 + (1) * z 47 * z 99 + (-1) * z 33 * z 99 = 0 := congrFun h.2 100
  have m47 := congrArg (fun q : ℝ => q*(t 26).2) e47
  have e48 : (1) * z 48 * z 71 + (-1) * z 12 * z 71 + (1) * z 48 * z 74 + (-1) * z 14 * z 74 + (1) * z 48 * z 95 + (-1) * z 28 * z 95 = 0 := congrFun h.2 101
  have m48 := congrArg (fun q : ℝ => q*(t 27).1) e48
  have e49 : (1) * z 49 * z 71 + (-1) * z 13 * z 71 + (1) * z 49 * z 74 + (-1) * z 15 * z 74 + (1) * z 49 * z 95 + (-1) * z 29 * z 95 = 0 := congrFun h.2 102
  have m49 := congrArg (fun q : ℝ => q*(t 27).2) e49
  have e50 : (1) * z 50 * z 65 + (-1) * z 8 * z 65 + (1) * z 50 * z 68 + (-1) * z 10 * z 68 + (1) * z 50 * z 97 + (-1) * z 30 * z 97 = 0 := congrFun h.2 103
  have m50 := congrArg (fun q : ℝ => q*(t 28).1) e50
  have e51 : (1) * z 51 * z 65 + (-1) * z 9 * z 65 + (1) * z 51 * z 68 + (-1) * z 11 * z 68 + (1) * z 51 * z 97 + (-1) * z 31 * z 97 = 0 := congrFun h.2 104
  have m51 := congrArg (fun q : ℝ => q*(t 28).2) e51
  have e52 : (1) * z 52 * z 67 + (-1) * z 10 * z 67 + (1) * z 52 * z 70 + (-1) * z 70 + (1) * z 52 * z 100 + (-1) * z 32 * z 100 = 0 := congrFun h.2 105
  have m52 := congrArg (fun q : ℝ => q*(t 29).1) e52
  have e53 : (1) * z 53 * z 67 + (-1) * z 11 * z 67 + (1) * z 53 * z 70 + (1) * z 53 * z 100 + (-1) * z 33 * z 100 = 0 := congrFun h.2 106
  have m53 := congrArg (fun q : ℝ => q*(t 29).2) e53
  have e54 : (1) * z 54 * z 69 + (-1) * z 69 + (1) * z 54 * z 72 + (-1) * z 12 * z 72 + (1) * z 54 * z 101 + (-1) * z 32 * z 101 = 0 := congrFun h.2 107
  have m54 := congrArg (fun q : ℝ => q*(t 30).1) e54
  have e55 : (1) * z 55 * z 69 + (1) * z 55 * z 72 + (-1) * z 13 * z 72 + (1) * z 55 * z 101 + (-1) * z 33 * z 101 = 0 := congrFun h.2 108
  have m55 := congrArg (fun q : ℝ => q*(t 30).2) e55
  have r0 : wt z 0*loss ((candidate z).vec 0) (Y.vec 0) = z 57*(-2*((z 0-(z 34))*((t 0).1-(t 20).1) + (z 1-(z 35))*((t 0).2-(t 20).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r1 : wt z 1*loss ((candidate z).vec 1) (Y.vec 1) = z 58*(-2*((z 0-(z 40))*((t 0).1-(t 23).1) + (z 1-(z 41))*((t 0).2-(t 23).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r2 : wt z 2*loss ((candidate z).vec 2) (Y.vec 2) = z 59*(-2*((z 2-(z 36))*((t 1).1-(t 21).1) + (z 3-(z 37))*((t 1).2-(t 21).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r3 : wt z 3*loss ((candidate z).vec 3) (Y.vec 3) = z 60*(-2*((z 2-(z 34))*((t 1).1-(t 20).1) + (z 3-(z 35))*((t 1).2-(t 20).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r4 : wt z 4*loss ((candidate z).vec 4) (Y.vec 4) = z 61*(-2*((z 4-(z 42))*((t 2).1-(t 24).1) + (z 5-(z 43))*((t 2).2-(t 24).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r5 : wt z 5*loss ((candidate z).vec 5) (Y.vec 5) = z 62*(-2*((z 4-(z 36))*((t 2).1-(t 21).1) + (z 5-(z 37))*((t 2).2-(t 21).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r6 : wt z 6*loss ((candidate z).vec 6) (Y.vec 6) = z 63*(-2*((z 6-(z 44))*((t 3).1-(t 25).1) + (z 7-(z 45))*((t 3).2-(t 25).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r7 : wt z 7*loss ((candidate z).vec 7) (Y.vec 7) = z 64*(-2*((z 6-(z 42))*((t 3).1-(t 24).1) + (z 7-(z 43))*((t 3).2-(t 24).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r8 : wt z 8*loss ((candidate z).vec 8) (Y.vec 8) = z 65*(-2*((z 8-(z 50))*((t 4).1-(t 28).1) + (z 9-(z 51))*((t 4).2-(t 28).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r9 : wt z 9*loss ((candidate z).vec 9) (Y.vec 9) = z 66*(-2*((z 8-(z 44))*((t 4).1-(t 25).1) + (z 9-(z 45))*((t 4).2-(t 25).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r10 : wt z 10*loss ((candidate z).vec 10) (Y.vec 10) = z 67*(-2*((z 10-(z 52))*((t 5).1-(t 29).1) + (z 11-(z 53))*((t 5).2-(t 29).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r11 : wt z 11*loss ((candidate z).vec 11) (Y.vec 11) = z 68*(-2*((z 10-(z 50))*((t 5).1-(t 28).1) + (z 11-(z 51))*((t 5).2-(t 28).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r12 : wt z 12*loss ((candidate z).vec 12) (Y.vec 12) = z 69*(-2*((1-(z 54))*(0-(t 30).1) + (0-(z 55))*(0-(t 30).2))) := by
    unfold loss; rw [vec_delta]
    rw [show node 12 = 6 by decide +kernel,zero]
    rfl
  have r13 : wt z 13*loss ((candidate z).vec 13) (Y.vec 13) = z 70*(-2*((1-(z 52))*(0-(t 29).1) + (0-(z 53))*(0-(t 29).2))) := by
    unfold loss; rw [vec_delta]
    rw [show node 13 = 6 by decide +kernel,zero]
    rfl
  have r14 : wt z 14*loss ((candidate z).vec 14) (Y.vec 14) = z 71*(-2*((z 12-(z 48))*((t 7).1-(t 27).1) + (z 13-(z 49))*((t 7).2-(t 27).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r15 : wt z 15*loss ((candidate z).vec 15) (Y.vec 15) = z 72*(-2*((z 12-(z 54))*((t 7).1-(t 30).1) + (z 13-(z 55))*((t 7).2-(t 30).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r16 : wt z 16*loss ((candidate z).vec 16) (Y.vec 16) = z 73*(-2*((z 14-(z 40))*((t 8).1-(t 23).1) + (z 15-(z 41))*((t 8).2-(t 23).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r17 : wt z 17*loss ((candidate z).vec 17) (Y.vec 17) = z 74*(-2*((z 14-(z 48))*((t 8).1-(t 27).1) + (z 15-(z 49))*((t 8).2-(t 27).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r18 : wt z 18*loss ((candidate z).vec 18) (Y.vec 18) = z 75*(-2*((z 16-(z 34))*((t 9).1-(t 20).1) + (z 17-(z 35))*((t 9).2-(t 20).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r19 : wt z 19*loss ((candidate z).vec 19) (Y.vec 19) = z 76*(-2*((z 16-(z 36))*((t 9).1-(t 21).1) + (z 17-(z 37))*((t 9).2-(t 21).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r20 : wt z 20*loss ((candidate z).vec 20) (Y.vec 20) = z 77*(-2*((z 16-(z 38))*((t 9).1-(t 22).1) + (z 17-(z 39))*((t 9).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r21 : wt z 21*loss ((candidate z).vec 21) (Y.vec 21) = z 78*(-2*((z 18-(z 34))*((t 10).1-(t 20).1) + (z 19-(z 35))*((t 10).2-(t 20).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r22 : wt z 22*loss ((candidate z).vec 22) (Y.vec 22) = z 79*(-2*((z 18-(z 38))*((t 10).1-(t 22).1) + (z 19-(z 39))*((t 10).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r23 : wt z 23*loss ((candidate z).vec 23) (Y.vec 23) = z 80*(-2*((z 18-(z 40))*((t 10).1-(t 23).1) + (z 19-(z 41))*((t 10).2-(t 23).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r24 : wt z 24*loss ((candidate z).vec 24) (Y.vec 24) = z 81*(-2*((z 20-(z 36))*((t 11).1-(t 21).1) + (z 21-(z 37))*((t 11).2-(t 21).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r25 : wt z 25*loss ((candidate z).vec 25) (Y.vec 25) = z 82*(-2*((z 20-(z 42))*((t 11).1-(t 24).1) + (z 21-(z 43))*((t 11).2-(t 24).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r26 : wt z 26*loss ((candidate z).vec 26) (Y.vec 26) = z 83*(-2*((z 20-(z 38))*((t 11).1-(t 22).1) + (z 21-(z 39))*((t 11).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r27 : wt z 27*loss ((candidate z).vec 27) (Y.vec 27) = z 84*(-2*((z 22-(z 38))*((t 12).1-(t 22).1) + (z 23-(z 39))*((t 12).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r28 : wt z 28*loss ((candidate z).vec 28) (Y.vec 28) = z 85*(-2*((z 22-(z 46))*((t 12).1-(t 26).1) + (z 23-(z 47))*((t 12).2-(t 26).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r29 : wt z 29*loss ((candidate z).vec 29) (Y.vec 29) = z 86*(-2*((z 22-(z 40))*((t 12).1-(t 23).1) + (z 23-(z 41))*((t 12).2-(t 23).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r30 : wt z 30*loss ((candidate z).vec 30) (Y.vec 30) = z 87*(-2*((z 24-(z 38))*((t 13).1-(t 22).1) + (z 25-(z 39))*((t 13).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r31 : wt z 31*loss ((candidate z).vec 31) (Y.vec 31) = z 88*(-2*((z 24-(z 42))*((t 13).1-(t 24).1) + (z 25-(z 43))*((t 13).2-(t 24).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r32 : wt z 32*loss ((candidate z).vec 32) (Y.vec 32) = z 89*(-2*((z 24-(z 44))*((t 13).1-(t 25).1) + (z 25-(z 45))*((t 13).2-(t 25).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r33 : wt z 33*loss ((candidate z).vec 33) (Y.vec 33) = z 90*(-2*((z 26-(z 38))*((t 14).1-(t 22).1) + (z 27-(z 39))*((t 14).2-(t 22).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r34 : wt z 34*loss ((candidate z).vec 34) (Y.vec 34) = z 91*(-2*((z 26-(z 44))*((t 14).1-(t 25).1) + (z 27-(z 45))*((t 14).2-(t 25).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r35 : wt z 35*loss ((candidate z).vec 35) (Y.vec 35) = z 92*(-2*((z 26-(z 46))*((t 14).1-(t 26).1) + (z 27-(z 47))*((t 14).2-(t 26).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r36 : wt z 36*loss ((candidate z).vec 36) (Y.vec 36) = z 93*(-2*((z 28-(z 40))*((t 15).1-(t 23).1) + (z 29-(z 41))*((t 15).2-(t 23).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r37 : wt z 37*loss ((candidate z).vec 37) (Y.vec 37) = z 94*(-2*((z 28-(z 46))*((t 15).1-(t 26).1) + (z 29-(z 47))*((t 15).2-(t 26).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r38 : wt z 38*loss ((candidate z).vec 38) (Y.vec 38) = z 95*(-2*((z 28-(z 48))*((t 15).1-(t 27).1) + (z 29-(z 49))*((t 15).2-(t 27).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r39 : wt z 39*loss ((candidate z).vec 39) (Y.vec 39) = z 96*(-2*((z 30-(z 44))*((t 16).1-(t 25).1) + (z 31-(z 45))*((t 16).2-(t 25).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r40 : wt z 40*loss ((candidate z).vec 40) (Y.vec 40) = z 97*(-2*((z 30-(z 50))*((t 16).1-(t 28).1) + (z 31-(z 51))*((t 16).2-(t 28).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r41 : wt z 41*loss ((candidate z).vec 41) (Y.vec 41) = z 98*(-2*((z 30-(z 46))*((t 16).1-(t 26).1) + (z 31-(z 47))*((t 16).2-(t 26).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r42 : wt z 42*loss ((candidate z).vec 42) (Y.vec 42) = 0 := zero_mul _
  have r43 : wt z 43*loss ((candidate z).vec 43) (Y.vec 43) = 0 := zero_mul _
  have r44 : wt z 44*loss ((candidate z).vec 44) (Y.vec 44) = 0 := zero_mul _
  have r45 : wt z 45*loss ((candidate z).vec 45) (Y.vec 45) = 0 := zero_mul _
  have r46 : wt z 46*loss ((candidate z).vec 46) (Y.vec 46) = 0 := zero_mul _
  have r47 : wt z 47*loss ((candidate z).vec 47) (Y.vec 47) = 0 := zero_mul _
  have r48 : wt z 48*loss ((candidate z).vec 48) (Y.vec 48) = z 99*(-2*((z 32-(z 46))*((t 19).1-(t 26).1) + (z 33-(z 47))*((t 19).2-(t 26).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r49 : wt z 49*loss ((candidate z).vec 49) (Y.vec 49) = z 100*(-2*((z 32-(z 52))*((t 19).1-(t 29).1) + (z 33-(z 53))*((t 19).2-(t 29).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r50 : wt z 50*loss ((candidate z).vec 50) (Y.vec 50) = z 101*(-2*((z 32-(z 54))*((t 19).1-(t 30).1) + (z 33-(z 55))*((t 19).2-(t 30).2))) := by
    unfold loss; rw [vec_delta]
    rfl
  have r51 : lam z 0*loss ((candidate z).rim 0) (Y.rim 0) = z 102*(-2*(z 0*(t 0).1 + z 1*(t 0).2)) := rfl
  have r52 : lam z 1*loss ((candidate z).rim 1) (Y.rim 1) = z 103*(-2*(z 2*(t 1).1 + z 3*(t 1).2)) := rfl
  have r53 : lam z 2*loss ((candidate z).rim 2) (Y.rim 2) = z 104*(-2*(z 4*(t 2).1 + z 5*(t 2).2)) := rfl
  have r54 : lam z 3*loss ((candidate z).rim 3) (Y.rim 3) = z 105*(-2*(z 6*(t 3).1 + z 7*(t 3).2)) := rfl
  have r55 : lam z 4*loss ((candidate z).rim 4) (Y.rim 4) = z 106*(-2*(z 8*(t 4).1 + z 9*(t 4).2)) := rfl
  have r56 : lam z 5*loss ((candidate z).rim 5) (Y.rim 5) = z 107*(-2*(z 10*(t 5).1 + z 11*(t 5).2)) := rfl
  have r57 : lam z 6*loss ((candidate z).rim 6) (Y.rim 6) = 0 := zero_mul _
  have r58 : lam z 7*loss ((candidate z).rim 7) (Y.rim 7) = z 108*(-2*(z 12*(t 7).1 + z 13*(t 7).2)) := rfl
  have r59 : lam z 8*loss ((candidate z).rim 8) (Y.rim 8) = z 109*(-2*(z 14*(t 8).1 + z 15*(t 8).2)) := rfl
  rw [unfold51,unfold9]
  simp only [r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59]
  linarith only [m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30,m31,m32,m33,m34,m35,m36,m37,m38,m39,m40,m41,m42,m43,m44,m45,m46,m47,m48,m49,m50,m51,m52,m53,m54,m55]
#print axioms equilibrium
end DiskCover.Plantri.Grid
