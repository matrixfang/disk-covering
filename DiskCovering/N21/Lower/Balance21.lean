import DiskCovering.N21.Lower.Mechanics21
namespace Cover21
open DiskCover Finset
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 20000
theorem equilibrium (Y : Frame) (pin : Y 46 = X 46) :
    ∑ i, weight i*loss (vec X i) (vec Y i) =
    ∑ j, radial j*loss (arc X j) (arc Y j) := by
  rw [expand68,expand12]
  have v (i : Fin 68) : loss (vec X i) (vec Y i) =
      -2*dot (vec X i) ((Y (ends i).1-X (ends i).1)-(Y (ends i).2-X (ends i).2)) := by
    unfold loss vec
    rw [show Y (ends i).1-Y (ends i).2-(X (ends i).1-X (ends i).2) =
      (Y (ends i).1-X (ends i).1)-(Y (ends i).2-X (ends i).2) by abel]
  simp only [v]
  have z : Y 46-X 46 = 0 := by rw [pin,sub_self]
  rw [show (ends 2).1 = 46 by decide +kernel, show (ends 3).1 = 46 by decide +kernel,z]
  change solution 93 * (-2*((solution 40-solution 0)*(((Y 20).1-solution 40)-((Y 0).1-solution 0)) + (solution 41-solution 1)*(((Y 20).2-solution 41)-((Y 0).2-solution 1)))) +
    solution 94 * (-2*((solution 40-solution 2)*(((Y 20).1-solution 40)-((Y 1).1-solution 2)) + (solution 41-solution 3)*(((Y 20).2-solution 41)-((Y 1).2-solution 3)))) +
    solution 95 * (-2*((1-solution 0)*(0-((Y 0).1-solution 0)) + (0-solution 1)*(0-((Y 0).2-solution 1)))) +
    solution 96 * (-2*((1-solution 20)*(0-((Y 10).1-solution 20)) + (0-solution 21)*(0-((Y 10).2-solution 21)))) +
    solution 97 * (-2*((solution 42-solution 2)*(((Y 21).1-solution 42)-((Y 1).1-solution 2)) + (solution 43-solution 3)*(((Y 21).2-solution 43)-((Y 1).2-solution 3)))) +
    solution 98 * (-2*((solution 42-solution 4)*(((Y 21).1-solution 42)-((Y 2).1-solution 4)) + (solution 43-solution 5)*(((Y 21).2-solution 43)-((Y 2).2-solution 5)))) +
    solution 99 * (-2*((solution 44-solution 4)*(((Y 22).1-solution 44)-((Y 2).1-solution 4)) + (solution 45-solution 5)*(((Y 22).2-solution 45)-((Y 2).2-solution 5)))) +
    solution 100 * (-2*((solution 44-solution 6)*(((Y 22).1-solution 44)-((Y 3).1-solution 6)) + (solution 45-solution 7)*(((Y 22).2-solution 45)-((Y 3).2-solution 7)))) +
    solution 101 * (-2*((solution 46-solution 6)*(((Y 23).1-solution 46)-((Y 3).1-solution 6)) + (solution 47-solution 7)*(((Y 23).2-solution 47)-((Y 3).2-solution 7)))) +
    solution 102 * (-2*((solution 46-solution 8)*(((Y 23).1-solution 46)-((Y 4).1-solution 8)) + (solution 47-solution 9)*(((Y 23).2-solution 47)-((Y 4).2-solution 9)))) +
    solution 103 * (-2*((solution 48-solution 8)*(((Y 24).1-solution 48)-((Y 4).1-solution 8)) + (solution 49-solution 9)*(((Y 24).2-solution 49)-((Y 4).2-solution 9)))) +
    solution 104 * (-2*((solution 48-solution 10)*(((Y 24).1-solution 48)-((Y 5).1-solution 10)) + (solution 49-solution 11)*(((Y 24).2-solution 49)-((Y 5).2-solution 11)))) +
    solution 105 * (-2*((solution 50-solution 10)*(((Y 25).1-solution 50)-((Y 5).1-solution 10)) + (solution 51-solution 11)*(((Y 25).2-solution 51)-((Y 5).2-solution 11)))) +
    solution 106 * (-2*((solution 50-solution 12)*(((Y 25).1-solution 50)-((Y 6).1-solution 12)) + (solution 51-solution 13)*(((Y 25).2-solution 51)-((Y 6).2-solution 13)))) +
    solution 107 * (-2*((solution 52-solution 12)*(((Y 26).1-solution 52)-((Y 6).1-solution 12)) + (solution 53-solution 13)*(((Y 26).2-solution 53)-((Y 6).2-solution 13)))) +
    solution 108 * (-2*((solution 52-solution 38)*(((Y 26).1-solution 52)-((Y 19).1-solution 38)) + (solution 53-solution 39)*(((Y 26).2-solution 53)-((Y 19).2-solution 39)))) +
    solution 109 * (-2*((solution 54-solution 14)*(((Y 27).1-solution 54)-((Y 7).1-solution 14)) + (solution 55-solution 15)*(((Y 27).2-solution 55)-((Y 7).2-solution 15)))) +
    solution 110 * (-2*((solution 54-solution 16)*(((Y 27).1-solution 54)-((Y 8).1-solution 16)) + (solution 55-solution 17)*(((Y 27).2-solution 55)-((Y 8).2-solution 17)))) +
    solution 111 * (-2*((solution 56-solution 14)*(((Y 28).1-solution 56)-((Y 7).1-solution 14)) + (solution 57-solution 15)*(((Y 28).2-solution 57)-((Y 7).2-solution 15)))) +
    solution 112 * (-2*((solution 56-solution 36)*(((Y 28).1-solution 56)-((Y 18).1-solution 36)) + (solution 57-solution 37)*(((Y 28).2-solution 57)-((Y 18).2-solution 37)))) +
    solution 113 * (-2*((solution 58-solution 16)*(((Y 29).1-solution 58)-((Y 8).1-solution 16)) + (solution 59-solution 17)*(((Y 29).2-solution 59)-((Y 8).2-solution 17)))) +
    solution 114 * (-2*((solution 58-solution 18)*(((Y 29).1-solution 58)-((Y 9).1-solution 18)) + (solution 59-solution 19)*(((Y 29).2-solution 59)-((Y 9).2-solution 19)))) +
    solution 115 * (-2*((solution 60-solution 18)*(((Y 30).1-solution 60)-((Y 9).1-solution 18)) + (solution 61-solution 19)*(((Y 30).2-solution 61)-((Y 9).2-solution 19)))) +
    solution 116 * (-2*((solution 60-solution 20)*(((Y 30).1-solution 60)-((Y 10).1-solution 20)) + (solution 61-solution 21)*(((Y 30).2-solution 61)-((Y 10).2-solution 21)))) +
    solution 117 * (-2*((solution 62-solution 36)*(((Y 31).1-solution 62)-((Y 18).1-solution 36)) + (solution 63-solution 37)*(((Y 31).2-solution 63)-((Y 18).2-solution 37)))) +
    solution 118 * (-2*((solution 62-solution 38)*(((Y 31).1-solution 62)-((Y 19).1-solution 38)) + (solution 63-solution 39)*(((Y 31).2-solution 63)-((Y 19).2-solution 39)))) +
    solution 119 * (-2*((solution 64-solution 0)*(((Y 32).1-solution 64)-((Y 0).1-solution 0)) + (solution 65-solution 1)*(((Y 32).2-solution 65)-((Y 0).2-solution 1)))) +
    solution 120 * (-2*((solution 64-solution 2)*(((Y 32).1-solution 64)-((Y 1).1-solution 2)) + (solution 65-solution 3)*(((Y 32).2-solution 65)-((Y 1).2-solution 3)))) +
    solution 121 * (-2*((solution 64-solution 28)*(((Y 32).1-solution 64)-((Y 14).1-solution 28)) + (solution 65-solution 29)*(((Y 32).2-solution 65)-((Y 14).2-solution 29)))) +
    solution 122 * (-2*((solution 66-solution 4)*(((Y 33).1-solution 66)-((Y 2).1-solution 4)) + (solution 67-solution 5)*(((Y 33).2-solution 67)-((Y 2).2-solution 5)))) +
    solution 123 * (-2*((solution 66-solution 6)*(((Y 33).1-solution 66)-((Y 3).1-solution 6)) + (solution 67-solution 7)*(((Y 33).2-solution 67)-((Y 3).2-solution 7)))) +
    solution 124 * (-2*((solution 66-solution 30)*(((Y 33).1-solution 66)-((Y 15).1-solution 30)) + (solution 67-solution 31)*(((Y 33).2-solution 67)-((Y 15).2-solution 31)))) +
    solution 125 * (-2*((solution 68-solution 4)*(((Y 34).1-solution 68)-((Y 2).1-solution 4)) + (solution 69-solution 5)*(((Y 34).2-solution 69)-((Y 2).2-solution 5)))) +
    solution 126 * (-2*((solution 68-solution 28)*(((Y 34).1-solution 68)-((Y 14).1-solution 28)) + (solution 69-solution 29)*(((Y 34).2-solution 69)-((Y 14).2-solution 29)))) +
    solution 127 * (-2*((solution 68-solution 30)*(((Y 34).1-solution 68)-((Y 15).1-solution 30)) + (solution 69-solution 31)*(((Y 34).2-solution 69)-((Y 15).2-solution 31)))) +
    solution 128 * (-2*((solution 70-solution 8)*(((Y 35).1-solution 70)-((Y 4).1-solution 8)) + (solution 71-solution 9)*(((Y 35).2-solution 71)-((Y 4).2-solution 9)))) +
    solution 129 * (-2*((solution 70-solution 22)*(((Y 35).1-solution 70)-((Y 11).1-solution 22)) + (solution 71-solution 23)*(((Y 35).2-solution 71)-((Y 11).2-solution 23)))) +
    solution 130 * (-2*((solution 70-solution 30)*(((Y 35).1-solution 70)-((Y 15).1-solution 30)) + (solution 71-solution 31)*(((Y 35).2-solution 71)-((Y 15).2-solution 31)))) +
    solution 131 * (-2*((solution 72-solution 10)*(((Y 36).1-solution 72)-((Y 5).1-solution 10)) + (solution 73-solution 11)*(((Y 36).2-solution 73)-((Y 5).2-solution 11)))) +
    solution 132 * (-2*((solution 72-solution 12)*(((Y 36).1-solution 72)-((Y 6).1-solution 12)) + (solution 73-solution 13)*(((Y 36).2-solution 73)-((Y 6).2-solution 13)))) +
    solution 133 * (-2*((solution 72-solution 22)*(((Y 36).1-solution 72)-((Y 11).1-solution 22)) + (solution 73-solution 23)*(((Y 36).2-solution 73)-((Y 11).2-solution 23)))) +
    solution 134 * (-2*((solution 74-solution 12)*(((Y 37).1-solution 74)-((Y 6).1-solution 12)) + (solution 75-solution 13)*(((Y 37).2-solution 75)-((Y 6).2-solution 13)))) +
    solution 135 * (-2*((solution 74-solution 22)*(((Y 37).1-solution 74)-((Y 11).1-solution 22)) + (solution 75-solution 23)*(((Y 37).2-solution 75)-((Y 11).2-solution 23)))) +
    solution 136 * (-2*((solution 74-solution 34)*(((Y 37).1-solution 74)-((Y 17).1-solution 34)) + (solution 75-solution 35)*(((Y 37).2-solution 75)-((Y 17).2-solution 35)))) +
    solution 137 * (-2*((solution 76-solution 12)*(((Y 38).1-solution 76)-((Y 6).1-solution 12)) + (solution 77-solution 13)*(((Y 38).2-solution 77)-((Y 6).2-solution 13)))) +
    solution 138 * (-2*((solution 76-solution 34)*(((Y 38).1-solution 76)-((Y 17).1-solution 34)) + (solution 77-solution 35)*(((Y 38).2-solution 77)-((Y 17).2-solution 35)))) +
    solution 139 * (-2*((solution 76-solution 38)*(((Y 38).1-solution 76)-((Y 19).1-solution 38)) + (solution 77-solution 39)*(((Y 38).2-solution 77)-((Y 19).2-solution 39)))) +
    solution 140 * (-2*((solution 78-solution 14)*(((Y 39).1-solution 78)-((Y 7).1-solution 14)) + (solution 79-solution 15)*(((Y 39).2-solution 79)-((Y 7).2-solution 15)))) +
    solution 141 * (-2*((solution 78-solution 16)*(((Y 39).1-solution 78)-((Y 8).1-solution 16)) + (solution 79-solution 17)*(((Y 39).2-solution 79)-((Y 8).2-solution 17)))) +
    solution 142 * (-2*((solution 78-solution 24)*(((Y 39).1-solution 78)-((Y 12).1-solution 24)) + (solution 79-solution 25)*(((Y 39).2-solution 79)-((Y 12).2-solution 25)))) +
    solution 143 * (-2*((solution 80-solution 16)*(((Y 40).1-solution 80)-((Y 8).1-solution 16)) + (solution 81-solution 17)*(((Y 40).2-solution 81)-((Y 8).2-solution 17)))) +
    solution 144 * (-2*((solution 80-solution 24)*(((Y 40).1-solution 80)-((Y 12).1-solution 24)) + (solution 81-solution 25)*(((Y 40).2-solution 81)-((Y 12).2-solution 25)))) +
    solution 145 * (-2*((solution 80-solution 26)*(((Y 40).1-solution 80)-((Y 13).1-solution 26)) + (solution 81-solution 27)*(((Y 40).2-solution 81)-((Y 13).2-solution 27)))) +
    solution 146 * (-2*((solution 82-solution 18)*(((Y 41).1-solution 82)-((Y 9).1-solution 18)) + (solution 83-solution 19)*(((Y 41).2-solution 83)-((Y 9).2-solution 19)))) +
    solution 147 * (-2*((solution 82-solution 20)*(((Y 41).1-solution 82)-((Y 10).1-solution 20)) + (solution 83-solution 21)*(((Y 41).2-solution 83)-((Y 10).2-solution 21)))) +
    solution 148 * (-2*((solution 82-solution 26)*(((Y 41).1-solution 82)-((Y 13).1-solution 26)) + (solution 83-solution 27)*(((Y 41).2-solution 83)-((Y 13).2-solution 27)))) +
    solution 149 * (-2*((solution 84-solution 22)*(((Y 42).1-solution 84)-((Y 11).1-solution 22)) + (solution 85-solution 23)*(((Y 42).2-solution 85)-((Y 11).2-solution 23)))) +
    solution 150 * (-2*((solution 84-solution 32)*(((Y 42).1-solution 84)-((Y 16).1-solution 32)) + (solution 85-solution 33)*(((Y 42).2-solution 85)-((Y 16).2-solution 33)))) +
    solution 151 * (-2*((solution 84-solution 34)*(((Y 42).1-solution 84)-((Y 17).1-solution 34)) + (solution 85-solution 35)*(((Y 42).2-solution 85)-((Y 17).2-solution 35)))) +
    solution 152 * (-2*((solution 86-solution 24)*(((Y 43).1-solution 86)-((Y 12).1-solution 24)) + (solution 87-solution 25)*(((Y 43).2-solution 87)-((Y 12).2-solution 25)))) +
    solution 153 * (-2*((solution 86-solution 26)*(((Y 43).1-solution 86)-((Y 13).1-solution 26)) + (solution 87-solution 27)*(((Y 43).2-solution 87)-((Y 13).2-solution 27)))) +
    solution 154 * (-2*((solution 86-solution 32)*(((Y 43).1-solution 86)-((Y 16).1-solution 32)) + (solution 87-solution 33)*(((Y 43).2-solution 87)-((Y 16).2-solution 33)))) +
    solution 155 * (-2*((solution 88-solution 24)*(((Y 44).1-solution 88)-((Y 12).1-solution 24)) + (solution 89-solution 25)*(((Y 44).2-solution 89)-((Y 12).2-solution 25)))) +
    solution 156 * (-2*((solution 88-solution 34)*(((Y 44).1-solution 88)-((Y 17).1-solution 34)) + (solution 89-solution 35)*(((Y 44).2-solution 89)-((Y 17).2-solution 35)))) +
    solution 157 * (-2*((solution 88-solution 36)*(((Y 44).1-solution 88)-((Y 18).1-solution 36)) + (solution 89-solution 37)*(((Y 44).2-solution 89)-((Y 18).2-solution 37)))) +
    solution 158 * (-2*((solution 90-solution 28)*(((Y 45).1-solution 90)-((Y 14).1-solution 28)) + (solution 91-solution 29)*(((Y 45).2-solution 91)-((Y 14).2-solution 29)))) +
    solution 159 * (-2*((solution 90-solution 30)*(((Y 45).1-solution 90)-((Y 15).1-solution 30)) + (solution 91-solution 31)*(((Y 45).2-solution 91)-((Y 15).2-solution 31)))) +
    solution 160 * (-2*((solution 90-solution 32)*(((Y 45).1-solution 90)-((Y 16).1-solution 32)) + (solution 91-solution 33)*(((Y 45).2-solution 91)-((Y 16).2-solution 33)))) =
    solution 161 * (-2*(solution 40*((Y 20).1-solution 40) + solution 41*((Y 20).2-solution 41))) +
    solution 162 * (-2*(solution 42*((Y 21).1-solution 42) + solution 43*((Y 21).2-solution 43))) +
    solution 163 * (-2*(solution 44*((Y 22).1-solution 44) + solution 45*((Y 22).2-solution 45))) +
    solution 164 * (-2*(solution 46*((Y 23).1-solution 46) + solution 47*((Y 23).2-solution 47))) +
    solution 165 * (-2*(solution 48*((Y 24).1-solution 48) + solution 49*((Y 24).2-solution 49))) +
    solution 166 * (-2*(solution 50*((Y 25).1-solution 50) + solution 51*((Y 25).2-solution 51))) +
    solution 167 * (-2*(solution 52*((Y 26).1-solution 52) + solution 53*((Y 26).2-solution 53))) +
    solution 168 * (-2*(solution 54*((Y 27).1-solution 54) + solution 55*((Y 27).2-solution 55))) +
    solution 169 * (-2*(solution 56*((Y 28).1-solution 56) + solution 57*((Y 28).2-solution 57))) +
    solution 170 * (-2*(solution 58*((Y 29).1-solution 58) + solution 59*((Y 29).2-solution 59))) +
    solution 171 * (-2*(solution 60*((Y 30).1-solution 60) + solution 61*((Y 30).2-solution 61))) +
    solution 172 * (-2*(solution 62*((Y 31).1-solution 62) + solution 63*((Y 31).2-solution 63)))
  have h0 : F solution 81 = 0 := congrFun root.2 (81 : Fin 173)
  change (1) * solution 0 * solution 93 + (-1) * solution 40 * solution 93 + (1) * solution 0 * solution 95 + (-1) * solution 95 + (1) * solution 0 * solution 119 + (-1) * solution 64 * solution 119 = 0 at h0
  have q0 := congrArg (fun a : ℝ => a*((Y 0).1-solution 0)) h0
  have h1 : F solution 82 = 0 := congrFun root.2 (82 : Fin 173)
  change (1) * solution 1 * solution 93 + (-1) * solution 41 * solution 93 + (1) * solution 1 * solution 95 + (1) * solution 1 * solution 119 + (-1) * solution 65 * solution 119 = 0 at h1
  have q1 := congrArg (fun a : ℝ => a*((Y 0).2-solution 1)) h1
  have h2 : F solution 83 = 0 := congrFun root.2 (83 : Fin 173)
  change (1) * solution 2 * solution 94 + (-1) * solution 40 * solution 94 + (1) * solution 2 * solution 97 + (-1) * solution 42 * solution 97 + (1) * solution 2 * solution 120 + (-1) * solution 64 * solution 120 = 0 at h2
  have q2 := congrArg (fun a : ℝ => a*((Y 1).1-solution 2)) h2
  have h3 : F solution 84 = 0 := congrFun root.2 (84 : Fin 173)
  change (1) * solution 3 * solution 94 + (-1) * solution 41 * solution 94 + (1) * solution 3 * solution 97 + (-1) * solution 43 * solution 97 + (1) * solution 3 * solution 120 + (-1) * solution 65 * solution 120 = 0 at h3
  have q3 := congrArg (fun a : ℝ => a*((Y 1).2-solution 3)) h3
  have h4 : F solution 85 = 0 := congrFun root.2 (85 : Fin 173)
  change (1) * solution 4 * solution 98 + (-1) * solution 42 * solution 98 + (1) * solution 4 * solution 99 + (-1) * solution 44 * solution 99 + (1) * solution 4 * solution 122 + (-1) * solution 66 * solution 122 + (1) * solution 4 * solution 125 + (-1) * solution 68 * solution 125 = 0 at h4
  have q4 := congrArg (fun a : ℝ => a*((Y 2).1-solution 4)) h4
  have h5 : F solution 86 = 0 := congrFun root.2 (86 : Fin 173)
  change (1) * solution 5 * solution 98 + (-1) * solution 43 * solution 98 + (1) * solution 5 * solution 99 + (-1) * solution 45 * solution 99 + (1) * solution 5 * solution 122 + (-1) * solution 67 * solution 122 + (1) * solution 5 * solution 125 + (-1) * solution 69 * solution 125 = 0 at h5
  have q5 := congrArg (fun a : ℝ => a*((Y 2).2-solution 5)) h5
  have h6 : F solution 87 = 0 := congrFun root.2 (87 : Fin 173)
  change (1) * solution 6 * solution 100 + (-1) * solution 44 * solution 100 + (1) * solution 6 * solution 101 + (-1) * solution 46 * solution 101 + (1) * solution 6 * solution 123 + (-1) * solution 66 * solution 123 = 0 at h6
  have q6 := congrArg (fun a : ℝ => a*((Y 3).1-solution 6)) h6
  have h7 : F solution 88 = 0 := congrFun root.2 (88 : Fin 173)
  change (1) * solution 7 * solution 100 + (-1) * solution 45 * solution 100 + (1) * solution 7 * solution 101 + (-1) * solution 47 * solution 101 + (1) * solution 7 * solution 123 + (-1) * solution 67 * solution 123 = 0 at h7
  have q7 := congrArg (fun a : ℝ => a*((Y 3).2-solution 7)) h7
  have h8 : F solution 89 = 0 := congrFun root.2 (89 : Fin 173)
  change (1) * solution 8 * solution 102 + (-1) * solution 46 * solution 102 + (1) * solution 8 * solution 103 + (-1) * solution 48 * solution 103 + (1) * solution 8 * solution 128 + (-1) * solution 70 * solution 128 = 0 at h8
  have q8 := congrArg (fun a : ℝ => a*((Y 4).1-solution 8)) h8
  have h9 : F solution 90 = 0 := congrFun root.2 (90 : Fin 173)
  change (1) * solution 9 * solution 102 + (-1) * solution 47 * solution 102 + (1) * solution 9 * solution 103 + (-1) * solution 49 * solution 103 + (1) * solution 9 * solution 128 + (-1) * solution 71 * solution 128 = 0 at h9
  have q9 := congrArg (fun a : ℝ => a*((Y 4).2-solution 9)) h9
  have h10 : F solution 91 = 0 := congrFun root.2 (91 : Fin 173)
  change (1) * solution 10 * solution 104 + (-1) * solution 48 * solution 104 + (1) * solution 10 * solution 105 + (-1) * solution 50 * solution 105 + (1) * solution 10 * solution 131 + (-1) * solution 72 * solution 131 = 0 at h10
  have q10 := congrArg (fun a : ℝ => a*((Y 5).1-solution 10)) h10
  have h11 : F solution 92 = 0 := congrFun root.2 (92 : Fin 173)
  change (1) * solution 11 * solution 104 + (-1) * solution 49 * solution 104 + (1) * solution 11 * solution 105 + (-1) * solution 51 * solution 105 + (1) * solution 11 * solution 131 + (-1) * solution 73 * solution 131 = 0 at h11
  have q11 := congrArg (fun a : ℝ => a*((Y 5).2-solution 11)) h11
  have h12 : F solution 93 = 0 := congrFun root.2 (93 : Fin 173)
  change (1) * solution 12 * solution 106 + (-1) * solution 50 * solution 106 + (1) * solution 12 * solution 107 + (-1) * solution 52 * solution 107 + (1) * solution 12 * solution 132 + (-1) * solution 72 * solution 132 + (1) * solution 12 * solution 134 + (-1) * solution 74 * solution 134 + (1) * solution 12 * solution 137 + (-1) * solution 76 * solution 137 = 0 at h12
  have q12 := congrArg (fun a : ℝ => a*((Y 6).1-solution 12)) h12
  have h13 : F solution 94 = 0 := congrFun root.2 (94 : Fin 173)
  change (1) * solution 13 * solution 106 + (-1) * solution 51 * solution 106 + (1) * solution 13 * solution 107 + (-1) * solution 53 * solution 107 + (1) * solution 13 * solution 132 + (-1) * solution 73 * solution 132 + (1) * solution 13 * solution 134 + (-1) * solution 75 * solution 134 + (1) * solution 13 * solution 137 + (-1) * solution 77 * solution 137 = 0 at h13
  have q13 := congrArg (fun a : ℝ => a*((Y 6).2-solution 13)) h13
  have h14 : F solution 95 = 0 := congrFun root.2 (95 : Fin 173)
  change (1) * solution 14 * solution 109 + (-1) * solution 54 * solution 109 + (1) * solution 14 * solution 111 + (-1) * solution 56 * solution 111 + (1) * solution 14 * solution 140 + (-1) * solution 78 * solution 140 = 0 at h14
  have q14 := congrArg (fun a : ℝ => a*((Y 7).1-solution 14)) h14
  have h15 : F solution 96 = 0 := congrFun root.2 (96 : Fin 173)
  change (1) * solution 15 * solution 109 + (-1) * solution 55 * solution 109 + (1) * solution 15 * solution 111 + (-1) * solution 57 * solution 111 + (1) * solution 15 * solution 140 + (-1) * solution 79 * solution 140 = 0 at h15
  have q15 := congrArg (fun a : ℝ => a*((Y 7).2-solution 15)) h15
  have h16 : F solution 97 = 0 := congrFun root.2 (97 : Fin 173)
  change (1) * solution 16 * solution 110 + (-1) * solution 54 * solution 110 + (1) * solution 16 * solution 113 + (-1) * solution 58 * solution 113 + (1) * solution 16 * solution 141 + (-1) * solution 78 * solution 141 + (1) * solution 16 * solution 143 + (-1) * solution 80 * solution 143 = 0 at h16
  have q16 := congrArg (fun a : ℝ => a*((Y 8).1-solution 16)) h16
  have h17 : F solution 98 = 0 := congrFun root.2 (98 : Fin 173)
  change (1) * solution 17 * solution 110 + (-1) * solution 55 * solution 110 + (1) * solution 17 * solution 113 + (-1) * solution 59 * solution 113 + (1) * solution 17 * solution 141 + (-1) * solution 79 * solution 141 + (1) * solution 17 * solution 143 + (-1) * solution 81 * solution 143 = 0 at h17
  have q17 := congrArg (fun a : ℝ => a*((Y 8).2-solution 17)) h17
  have h18 : F solution 99 = 0 := congrFun root.2 (99 : Fin 173)
  change (1) * solution 18 * solution 114 + (-1) * solution 58 * solution 114 + (1) * solution 18 * solution 115 + (-1) * solution 60 * solution 115 + (1) * solution 18 * solution 146 + (-1) * solution 82 * solution 146 = 0 at h18
  have q18 := congrArg (fun a : ℝ => a*((Y 9).1-solution 18)) h18
  have h19 : F solution 100 = 0 := congrFun root.2 (100 : Fin 173)
  change (1) * solution 19 * solution 114 + (-1) * solution 59 * solution 114 + (1) * solution 19 * solution 115 + (-1) * solution 61 * solution 115 + (1) * solution 19 * solution 146 + (-1) * solution 83 * solution 146 = 0 at h19
  have q19 := congrArg (fun a : ℝ => a*((Y 9).2-solution 19)) h19
  have h20 : F solution 101 = 0 := congrFun root.2 (101 : Fin 173)
  change (1) * solution 20 * solution 96 + (-1) * solution 96 + (1) * solution 20 * solution 116 + (-1) * solution 60 * solution 116 + (1) * solution 20 * solution 147 + (-1) * solution 82 * solution 147 = 0 at h20
  have q20 := congrArg (fun a : ℝ => a*((Y 10).1-solution 20)) h20
  have h21 : F solution 102 = 0 := congrFun root.2 (102 : Fin 173)
  change (1) * solution 21 * solution 96 + (1) * solution 21 * solution 116 + (-1) * solution 61 * solution 116 + (1) * solution 21 * solution 147 + (-1) * solution 83 * solution 147 = 0 at h21
  have q21 := congrArg (fun a : ℝ => a*((Y 10).2-solution 21)) h21
  have h22 : F solution 103 = 0 := congrFun root.2 (103 : Fin 173)
  change (1) * solution 22 * solution 129 + (-1) * solution 70 * solution 129 + (1) * solution 22 * solution 133 + (-1) * solution 72 * solution 133 + (1) * solution 22 * solution 135 + (-1) * solution 74 * solution 135 + (1) * solution 22 * solution 149 + (-1) * solution 84 * solution 149 = 0 at h22
  have q22 := congrArg (fun a : ℝ => a*((Y 11).1-solution 22)) h22
  have h23 : F solution 104 = 0 := congrFun root.2 (104 : Fin 173)
  change (1) * solution 23 * solution 129 + (-1) * solution 71 * solution 129 + (1) * solution 23 * solution 133 + (-1) * solution 73 * solution 133 + (1) * solution 23 * solution 135 + (-1) * solution 75 * solution 135 + (1) * solution 23 * solution 149 + (-1) * solution 85 * solution 149 = 0 at h23
  have q23 := congrArg (fun a : ℝ => a*((Y 11).2-solution 23)) h23
  have h24 : F solution 105 = 0 := congrFun root.2 (105 : Fin 173)
  change (1) * solution 24 * solution 142 + (-1) * solution 78 * solution 142 + (1) * solution 24 * solution 144 + (-1) * solution 80 * solution 144 + (1) * solution 24 * solution 152 + (-1) * solution 86 * solution 152 + (1) * solution 24 * solution 155 + (-1) * solution 88 * solution 155 = 0 at h24
  have q24 := congrArg (fun a : ℝ => a*((Y 12).1-solution 24)) h24
  have h25 : F solution 106 = 0 := congrFun root.2 (106 : Fin 173)
  change (1) * solution 25 * solution 142 + (-1) * solution 79 * solution 142 + (1) * solution 25 * solution 144 + (-1) * solution 81 * solution 144 + (1) * solution 25 * solution 152 + (-1) * solution 87 * solution 152 + (1) * solution 25 * solution 155 + (-1) * solution 89 * solution 155 = 0 at h25
  have q25 := congrArg (fun a : ℝ => a*((Y 12).2-solution 25)) h25
  have h26 : F solution 107 = 0 := congrFun root.2 (107 : Fin 173)
  change (1) * solution 26 * solution 145 + (-1) * solution 80 * solution 145 + (1) * solution 26 * solution 148 + (-1) * solution 82 * solution 148 + (1) * solution 26 * solution 153 + (-1) * solution 86 * solution 153 = 0 at h26
  have q26 := congrArg (fun a : ℝ => a*((Y 13).1-solution 26)) h26
  have h27 : F solution 108 = 0 := congrFun root.2 (108 : Fin 173)
  change (1) * solution 27 * solution 145 + (-1) * solution 81 * solution 145 + (1) * solution 27 * solution 148 + (-1) * solution 83 * solution 148 + (1) * solution 27 * solution 153 + (-1) * solution 87 * solution 153 = 0 at h27
  have q27 := congrArg (fun a : ℝ => a*((Y 13).2-solution 27)) h27
  have h28 : F solution 109 = 0 := congrFun root.2 (109 : Fin 173)
  change (1) * solution 28 * solution 121 + (-1) * solution 64 * solution 121 + (1) * solution 28 * solution 126 + (-1) * solution 68 * solution 126 + (1) * solution 28 * solution 158 + (-1) * solution 90 * solution 158 = 0 at h28
  have q28 := congrArg (fun a : ℝ => a*((Y 14).1-solution 28)) h28
  have h29 : F solution 110 = 0 := congrFun root.2 (110 : Fin 173)
  change (1) * solution 29 * solution 121 + (-1) * solution 65 * solution 121 + (1) * solution 29 * solution 126 + (-1) * solution 69 * solution 126 + (1) * solution 29 * solution 158 + (-1) * solution 91 * solution 158 = 0 at h29
  have q29 := congrArg (fun a : ℝ => a*((Y 14).2-solution 29)) h29
  have h30 : F solution 111 = 0 := congrFun root.2 (111 : Fin 173)
  change (1) * solution 30 * solution 124 + (-1) * solution 66 * solution 124 + (1) * solution 30 * solution 127 + (-1) * solution 68 * solution 127 + (1) * solution 30 * solution 130 + (-1) * solution 70 * solution 130 + (1) * solution 30 * solution 159 + (-1) * solution 90 * solution 159 = 0 at h30
  have q30 := congrArg (fun a : ℝ => a*((Y 15).1-solution 30)) h30
  have h31 : F solution 112 = 0 := congrFun root.2 (112 : Fin 173)
  change (1) * solution 31 * solution 124 + (-1) * solution 67 * solution 124 + (1) * solution 31 * solution 127 + (-1) * solution 69 * solution 127 + (1) * solution 31 * solution 130 + (-1) * solution 71 * solution 130 + (1) * solution 31 * solution 159 + (-1) * solution 91 * solution 159 = 0 at h31
  have q31 := congrArg (fun a : ℝ => a*((Y 15).2-solution 31)) h31
  have h32 : F solution 113 = 0 := congrFun root.2 (113 : Fin 173)
  change (1) * solution 32 * solution 150 + (-1) * solution 84 * solution 150 + (1) * solution 32 * solution 154 + (-1) * solution 86 * solution 154 + (1) * solution 32 * solution 160 + (-1) * solution 90 * solution 160 = 0 at h32
  have q32 := congrArg (fun a : ℝ => a*((Y 16).1-solution 32)) h32
  have h33 : F solution 114 = 0 := congrFun root.2 (114 : Fin 173)
  change (1) * solution 33 * solution 150 + (-1) * solution 85 * solution 150 + (1) * solution 33 * solution 154 + (-1) * solution 87 * solution 154 + (1) * solution 33 * solution 160 + (-1) * solution 91 * solution 160 = 0 at h33
  have q33 := congrArg (fun a : ℝ => a*((Y 16).2-solution 33)) h33
  have h34 : F solution 115 = 0 := congrFun root.2 (115 : Fin 173)
  change (1) * solution 34 * solution 136 + (-1) * solution 74 * solution 136 + (1) * solution 34 * solution 138 + (-1) * solution 76 * solution 138 + (1) * solution 34 * solution 151 + (-1) * solution 84 * solution 151 + (1) * solution 34 * solution 156 + (-1) * solution 88 * solution 156 = 0 at h34
  have q34 := congrArg (fun a : ℝ => a*((Y 17).1-solution 34)) h34
  have h35 : F solution 116 = 0 := congrFun root.2 (116 : Fin 173)
  change (1) * solution 35 * solution 136 + (-1) * solution 75 * solution 136 + (1) * solution 35 * solution 138 + (-1) * solution 77 * solution 138 + (1) * solution 35 * solution 151 + (-1) * solution 85 * solution 151 + (1) * solution 35 * solution 156 + (-1) * solution 89 * solution 156 = 0 at h35
  have q35 := congrArg (fun a : ℝ => a*((Y 17).2-solution 35)) h35
  have h36 : F solution 117 = 0 := congrFun root.2 (117 : Fin 173)
  change (1) * solution 36 * solution 112 + (-1) * solution 56 * solution 112 + (1) * solution 36 * solution 117 + (-1) * solution 62 * solution 117 + (1) * solution 36 * solution 157 + (-1) * solution 88 * solution 157 = 0 at h36
  have q36 := congrArg (fun a : ℝ => a*((Y 18).1-solution 36)) h36
  have h37 : F solution 118 = 0 := congrFun root.2 (118 : Fin 173)
  change (1) * solution 37 * solution 112 + (-1) * solution 57 * solution 112 + (1) * solution 37 * solution 117 + (-1) * solution 63 * solution 117 + (1) * solution 37 * solution 157 + (-1) * solution 89 * solution 157 = 0 at h37
  have q37 := congrArg (fun a : ℝ => a*((Y 18).2-solution 37)) h37
  have h38 : F solution 119 = 0 := congrFun root.2 (119 : Fin 173)
  change (1) * solution 38 * solution 108 + (-1) * solution 52 * solution 108 + (1) * solution 38 * solution 118 + (-1) * solution 62 * solution 118 + (1) * solution 38 * solution 139 + (-1) * solution 76 * solution 139 = 0 at h38
  have q38 := congrArg (fun a : ℝ => a*((Y 19).1-solution 38)) h38
  have h39 : F solution 120 = 0 := congrFun root.2 (120 : Fin 173)
  change (1) * solution 39 * solution 108 + (-1) * solution 53 * solution 108 + (1) * solution 39 * solution 118 + (-1) * solution 63 * solution 118 + (1) * solution 39 * solution 139 + (-1) * solution 77 * solution 139 = 0 at h39
  have q39 := congrArg (fun a : ℝ => a*((Y 19).2-solution 39)) h39
  have h40 : F solution 121 = 0 := congrFun root.2 (121 : Fin 173)
  change (-1) * solution 0 * solution 93 + (1) * solution 40 * solution 93 + (-1) * solution 2 * solution 94 + (1) * solution 40 * solution 94 + (-1) * solution 40 * solution 161 = 0 at h40
  have q40 := congrArg (fun a : ℝ => a*((Y 20).1-solution 40)) h40
  have h41 : F solution 122 = 0 := congrFun root.2 (122 : Fin 173)
  change (-1) * solution 1 * solution 93 + (1) * solution 41 * solution 93 + (-1) * solution 3 * solution 94 + (1) * solution 41 * solution 94 + (-1) * solution 41 * solution 161 = 0 at h41
  have q41 := congrArg (fun a : ℝ => a*((Y 20).2-solution 41)) h41
  have h42 : F solution 123 = 0 := congrFun root.2 (123 : Fin 173)
  change (-1) * solution 2 * solution 97 + (1) * solution 42 * solution 97 + (-1) * solution 4 * solution 98 + (1) * solution 42 * solution 98 + (-1) * solution 42 * solution 162 = 0 at h42
  have q42 := congrArg (fun a : ℝ => a*((Y 21).1-solution 42)) h42
  have h43 : F solution 124 = 0 := congrFun root.2 (124 : Fin 173)
  change (-1) * solution 3 * solution 97 + (1) * solution 43 * solution 97 + (-1) * solution 5 * solution 98 + (1) * solution 43 * solution 98 + (-1) * solution 43 * solution 162 = 0 at h43
  have q43 := congrArg (fun a : ℝ => a*((Y 21).2-solution 43)) h43
  have h44 : F solution 125 = 0 := congrFun root.2 (125 : Fin 173)
  change (-1) * solution 4 * solution 99 + (1) * solution 44 * solution 99 + (-1) * solution 6 * solution 100 + (1) * solution 44 * solution 100 + (-1) * solution 44 * solution 163 = 0 at h44
  have q44 := congrArg (fun a : ℝ => a*((Y 22).1-solution 44)) h44
  have h45 : F solution 126 = 0 := congrFun root.2 (126 : Fin 173)
  change (-1) * solution 5 * solution 99 + (1) * solution 45 * solution 99 + (-1) * solution 7 * solution 100 + (1) * solution 45 * solution 100 + (-1) * solution 45 * solution 163 = 0 at h45
  have q45 := congrArg (fun a : ℝ => a*((Y 22).2-solution 45)) h45
  have h46 : F solution 127 = 0 := congrFun root.2 (127 : Fin 173)
  change (-1) * solution 6 * solution 101 + (1) * solution 46 * solution 101 + (-1) * solution 8 * solution 102 + (1) * solution 46 * solution 102 + (-1) * solution 46 * solution 164 = 0 at h46
  have q46 := congrArg (fun a : ℝ => a*((Y 23).1-solution 46)) h46
  have h47 : F solution 128 = 0 := congrFun root.2 (128 : Fin 173)
  change (-1) * solution 7 * solution 101 + (1) * solution 47 * solution 101 + (-1) * solution 9 * solution 102 + (1) * solution 47 * solution 102 + (-1) * solution 47 * solution 164 = 0 at h47
  have q47 := congrArg (fun a : ℝ => a*((Y 23).2-solution 47)) h47
  have h48 : F solution 129 = 0 := congrFun root.2 (129 : Fin 173)
  change (-1) * solution 8 * solution 103 + (1) * solution 48 * solution 103 + (-1) * solution 10 * solution 104 + (1) * solution 48 * solution 104 + (-1) * solution 48 * solution 165 = 0 at h48
  have q48 := congrArg (fun a : ℝ => a*((Y 24).1-solution 48)) h48
  have h49 : F solution 130 = 0 := congrFun root.2 (130 : Fin 173)
  change (-1) * solution 9 * solution 103 + (1) * solution 49 * solution 103 + (-1) * solution 11 * solution 104 + (1) * solution 49 * solution 104 + (-1) * solution 49 * solution 165 = 0 at h49
  have q49 := congrArg (fun a : ℝ => a*((Y 24).2-solution 49)) h49
  have h50 : F solution 131 = 0 := congrFun root.2 (131 : Fin 173)
  change (-1) * solution 10 * solution 105 + (1) * solution 50 * solution 105 + (-1) * solution 12 * solution 106 + (1) * solution 50 * solution 106 + (-1) * solution 50 * solution 166 = 0 at h50
  have q50 := congrArg (fun a : ℝ => a*((Y 25).1-solution 50)) h50
  have h51 : F solution 132 = 0 := congrFun root.2 (132 : Fin 173)
  change (-1) * solution 11 * solution 105 + (1) * solution 51 * solution 105 + (-1) * solution 13 * solution 106 + (1) * solution 51 * solution 106 + (-1) * solution 51 * solution 166 = 0 at h51
  have q51 := congrArg (fun a : ℝ => a*((Y 25).2-solution 51)) h51
  have h52 : F solution 133 = 0 := congrFun root.2 (133 : Fin 173)
  change (-1) * solution 12 * solution 107 + (1) * solution 52 * solution 107 + (-1) * solution 38 * solution 108 + (1) * solution 52 * solution 108 + (-1) * solution 52 * solution 167 = 0 at h52
  have q52 := congrArg (fun a : ℝ => a*((Y 26).1-solution 52)) h52
  have h53 : F solution 134 = 0 := congrFun root.2 (134 : Fin 173)
  change (-1) * solution 13 * solution 107 + (1) * solution 53 * solution 107 + (-1) * solution 39 * solution 108 + (1) * solution 53 * solution 108 + (-1) * solution 53 * solution 167 = 0 at h53
  have q53 := congrArg (fun a : ℝ => a*((Y 26).2-solution 53)) h53
  have h54 : F solution 135 = 0 := congrFun root.2 (135 : Fin 173)
  change (-1) * solution 14 * solution 109 + (1) * solution 54 * solution 109 + (-1) * solution 16 * solution 110 + (1) * solution 54 * solution 110 + (-1) * solution 54 * solution 168 = 0 at h54
  have q54 := congrArg (fun a : ℝ => a*((Y 27).1-solution 54)) h54
  have h55 : F solution 136 = 0 := congrFun root.2 (136 : Fin 173)
  change (-1) * solution 15 * solution 109 + (1) * solution 55 * solution 109 + (-1) * solution 17 * solution 110 + (1) * solution 55 * solution 110 + (-1) * solution 55 * solution 168 = 0 at h55
  have q55 := congrArg (fun a : ℝ => a*((Y 27).2-solution 55)) h55
  have h56 : F solution 137 = 0 := congrFun root.2 (137 : Fin 173)
  change (-1) * solution 14 * solution 111 + (1) * solution 56 * solution 111 + (-1) * solution 36 * solution 112 + (1) * solution 56 * solution 112 + (-1) * solution 56 * solution 169 = 0 at h56
  have q56 := congrArg (fun a : ℝ => a*((Y 28).1-solution 56)) h56
  have h57 : F solution 138 = 0 := congrFun root.2 (138 : Fin 173)
  change (-1) * solution 15 * solution 111 + (1) * solution 57 * solution 111 + (-1) * solution 37 * solution 112 + (1) * solution 57 * solution 112 + (-1) * solution 57 * solution 169 = 0 at h57
  have q57 := congrArg (fun a : ℝ => a*((Y 28).2-solution 57)) h57
  have h58 : F solution 139 = 0 := congrFun root.2 (139 : Fin 173)
  change (-1) * solution 16 * solution 113 + (1) * solution 58 * solution 113 + (-1) * solution 18 * solution 114 + (1) * solution 58 * solution 114 + (-1) * solution 58 * solution 170 = 0 at h58
  have q58 := congrArg (fun a : ℝ => a*((Y 29).1-solution 58)) h58
  have h59 : F solution 140 = 0 := congrFun root.2 (140 : Fin 173)
  change (-1) * solution 17 * solution 113 + (1) * solution 59 * solution 113 + (-1) * solution 19 * solution 114 + (1) * solution 59 * solution 114 + (-1) * solution 59 * solution 170 = 0 at h59
  have q59 := congrArg (fun a : ℝ => a*((Y 29).2-solution 59)) h59
  have h60 : F solution 141 = 0 := congrFun root.2 (141 : Fin 173)
  change (-1) * solution 18 * solution 115 + (1) * solution 60 * solution 115 + (-1) * solution 20 * solution 116 + (1) * solution 60 * solution 116 + (-1) * solution 60 * solution 171 = 0 at h60
  have q60 := congrArg (fun a : ℝ => a*((Y 30).1-solution 60)) h60
  have h61 : F solution 142 = 0 := congrFun root.2 (142 : Fin 173)
  change (-1) * solution 19 * solution 115 + (1) * solution 61 * solution 115 + (-1) * solution 21 * solution 116 + (1) * solution 61 * solution 116 + (-1) * solution 61 * solution 171 = 0 at h61
  have q61 := congrArg (fun a : ℝ => a*((Y 30).2-solution 61)) h61
  have h62 : F solution 143 = 0 := congrFun root.2 (143 : Fin 173)
  change (-1) * solution 36 * solution 117 + (1) * solution 62 * solution 117 + (-1) * solution 38 * solution 118 + (1) * solution 62 * solution 118 + (-1) * solution 62 * solution 172 = 0 at h62
  have q62 := congrArg (fun a : ℝ => a*((Y 31).1-solution 62)) h62
  have h63 : F solution 144 = 0 := congrFun root.2 (144 : Fin 173)
  change (-1) * solution 37 * solution 117 + (1) * solution 63 * solution 117 + (-1) * solution 39 * solution 118 + (1) * solution 63 * solution 118 + (-1) * solution 63 * solution 172 = 0 at h63
  have q63 := congrArg (fun a : ℝ => a*((Y 31).2-solution 63)) h63
  have h64 : F solution 145 = 0 := congrFun root.2 (145 : Fin 173)
  change (-1) * solution 0 * solution 119 + (1) * solution 64 * solution 119 + (-1) * solution 2 * solution 120 + (1) * solution 64 * solution 120 + (-1) * solution 28 * solution 121 + (1) * solution 64 * solution 121 = 0 at h64
  have q64 := congrArg (fun a : ℝ => a*((Y 32).1-solution 64)) h64
  have h65 : F solution 146 = 0 := congrFun root.2 (146 : Fin 173)
  change (-1) * solution 1 * solution 119 + (1) * solution 65 * solution 119 + (-1) * solution 3 * solution 120 + (1) * solution 65 * solution 120 + (-1) * solution 29 * solution 121 + (1) * solution 65 * solution 121 = 0 at h65
  have q65 := congrArg (fun a : ℝ => a*((Y 32).2-solution 65)) h65
  have h66 : F solution 147 = 0 := congrFun root.2 (147 : Fin 173)
  change (-1) * solution 4 * solution 122 + (1) * solution 66 * solution 122 + (-1) * solution 6 * solution 123 + (1) * solution 66 * solution 123 + (-1) * solution 30 * solution 124 + (1) * solution 66 * solution 124 = 0 at h66
  have q66 := congrArg (fun a : ℝ => a*((Y 33).1-solution 66)) h66
  have h67 : F solution 148 = 0 := congrFun root.2 (148 : Fin 173)
  change (-1) * solution 5 * solution 122 + (1) * solution 67 * solution 122 + (-1) * solution 7 * solution 123 + (1) * solution 67 * solution 123 + (-1) * solution 31 * solution 124 + (1) * solution 67 * solution 124 = 0 at h67
  have q67 := congrArg (fun a : ℝ => a*((Y 33).2-solution 67)) h67
  have h68 : F solution 149 = 0 := congrFun root.2 (149 : Fin 173)
  change (-1) * solution 4 * solution 125 + (1) * solution 68 * solution 125 + (-1) * solution 28 * solution 126 + (1) * solution 68 * solution 126 + (-1) * solution 30 * solution 127 + (1) * solution 68 * solution 127 = 0 at h68
  have q68 := congrArg (fun a : ℝ => a*((Y 34).1-solution 68)) h68
  have h69 : F solution 150 = 0 := congrFun root.2 (150 : Fin 173)
  change (-1) * solution 5 * solution 125 + (1) * solution 69 * solution 125 + (-1) * solution 29 * solution 126 + (1) * solution 69 * solution 126 + (-1) * solution 31 * solution 127 + (1) * solution 69 * solution 127 = 0 at h69
  have q69 := congrArg (fun a : ℝ => a*((Y 34).2-solution 69)) h69
  have h70 : F solution 151 = 0 := congrFun root.2 (151 : Fin 173)
  change (-1) * solution 8 * solution 128 + (1) * solution 70 * solution 128 + (-1) * solution 22 * solution 129 + (1) * solution 70 * solution 129 + (-1) * solution 30 * solution 130 + (1) * solution 70 * solution 130 = 0 at h70
  have q70 := congrArg (fun a : ℝ => a*((Y 35).1-solution 70)) h70
  have h71 : F solution 152 = 0 := congrFun root.2 (152 : Fin 173)
  change (-1) * solution 9 * solution 128 + (1) * solution 71 * solution 128 + (-1) * solution 23 * solution 129 + (1) * solution 71 * solution 129 + (-1) * solution 31 * solution 130 + (1) * solution 71 * solution 130 = 0 at h71
  have q71 := congrArg (fun a : ℝ => a*((Y 35).2-solution 71)) h71
  have h72 : F solution 153 = 0 := congrFun root.2 (153 : Fin 173)
  change (-1) * solution 10 * solution 131 + (1) * solution 72 * solution 131 + (-1) * solution 12 * solution 132 + (1) * solution 72 * solution 132 + (-1) * solution 22 * solution 133 + (1) * solution 72 * solution 133 = 0 at h72
  have q72 := congrArg (fun a : ℝ => a*((Y 36).1-solution 72)) h72
  have h73 : F solution 154 = 0 := congrFun root.2 (154 : Fin 173)
  change (-1) * solution 11 * solution 131 + (1) * solution 73 * solution 131 + (-1) * solution 13 * solution 132 + (1) * solution 73 * solution 132 + (-1) * solution 23 * solution 133 + (1) * solution 73 * solution 133 = 0 at h73
  have q73 := congrArg (fun a : ℝ => a*((Y 36).2-solution 73)) h73
  have h74 : F solution 155 = 0 := congrFun root.2 (155 : Fin 173)
  change (-1) * solution 12 * solution 134 + (1) * solution 74 * solution 134 + (-1) * solution 22 * solution 135 + (1) * solution 74 * solution 135 + (-1) * solution 34 * solution 136 + (1) * solution 74 * solution 136 = 0 at h74
  have q74 := congrArg (fun a : ℝ => a*((Y 37).1-solution 74)) h74
  have h75 : F solution 156 = 0 := congrFun root.2 (156 : Fin 173)
  change (-1) * solution 13 * solution 134 + (1) * solution 75 * solution 134 + (-1) * solution 23 * solution 135 + (1) * solution 75 * solution 135 + (-1) * solution 35 * solution 136 + (1) * solution 75 * solution 136 = 0 at h75
  have q75 := congrArg (fun a : ℝ => a*((Y 37).2-solution 75)) h75
  have h76 : F solution 157 = 0 := congrFun root.2 (157 : Fin 173)
  change (-1) * solution 12 * solution 137 + (1) * solution 76 * solution 137 + (-1) * solution 34 * solution 138 + (1) * solution 76 * solution 138 + (-1) * solution 38 * solution 139 + (1) * solution 76 * solution 139 = 0 at h76
  have q76 := congrArg (fun a : ℝ => a*((Y 38).1-solution 76)) h76
  have h77 : F solution 158 = 0 := congrFun root.2 (158 : Fin 173)
  change (-1) * solution 13 * solution 137 + (1) * solution 77 * solution 137 + (-1) * solution 35 * solution 138 + (1) * solution 77 * solution 138 + (-1) * solution 39 * solution 139 + (1) * solution 77 * solution 139 = 0 at h77
  have q77 := congrArg (fun a : ℝ => a*((Y 38).2-solution 77)) h77
  have h78 : F solution 159 = 0 := congrFun root.2 (159 : Fin 173)
  change (-1) * solution 14 * solution 140 + (1) * solution 78 * solution 140 + (-1) * solution 16 * solution 141 + (1) * solution 78 * solution 141 + (-1) * solution 24 * solution 142 + (1) * solution 78 * solution 142 = 0 at h78
  have q78 := congrArg (fun a : ℝ => a*((Y 39).1-solution 78)) h78
  have h79 : F solution 160 = 0 := congrFun root.2 (160 : Fin 173)
  change (-1) * solution 15 * solution 140 + (1) * solution 79 * solution 140 + (-1) * solution 17 * solution 141 + (1) * solution 79 * solution 141 + (-1) * solution 25 * solution 142 + (1) * solution 79 * solution 142 = 0 at h79
  have q79 := congrArg (fun a : ℝ => a*((Y 39).2-solution 79)) h79
  have h80 : F solution 161 = 0 := congrFun root.2 (161 : Fin 173)
  change (-1) * solution 16 * solution 143 + (1) * solution 80 * solution 143 + (-1) * solution 24 * solution 144 + (1) * solution 80 * solution 144 + (-1) * solution 26 * solution 145 + (1) * solution 80 * solution 145 = 0 at h80
  have q80 := congrArg (fun a : ℝ => a*((Y 40).1-solution 80)) h80
  have h81 : F solution 162 = 0 := congrFun root.2 (162 : Fin 173)
  change (-1) * solution 17 * solution 143 + (1) * solution 81 * solution 143 + (-1) * solution 25 * solution 144 + (1) * solution 81 * solution 144 + (-1) * solution 27 * solution 145 + (1) * solution 81 * solution 145 = 0 at h81
  have q81 := congrArg (fun a : ℝ => a*((Y 40).2-solution 81)) h81
  have h82 : F solution 163 = 0 := congrFun root.2 (163 : Fin 173)
  change (-1) * solution 18 * solution 146 + (1) * solution 82 * solution 146 + (-1) * solution 20 * solution 147 + (1) * solution 82 * solution 147 + (-1) * solution 26 * solution 148 + (1) * solution 82 * solution 148 = 0 at h82
  have q82 := congrArg (fun a : ℝ => a*((Y 41).1-solution 82)) h82
  have h83 : F solution 164 = 0 := congrFun root.2 (164 : Fin 173)
  change (-1) * solution 19 * solution 146 + (1) * solution 83 * solution 146 + (-1) * solution 21 * solution 147 + (1) * solution 83 * solution 147 + (-1) * solution 27 * solution 148 + (1) * solution 83 * solution 148 = 0 at h83
  have q83 := congrArg (fun a : ℝ => a*((Y 41).2-solution 83)) h83
  have h84 : F solution 165 = 0 := congrFun root.2 (165 : Fin 173)
  change (-1) * solution 22 * solution 149 + (1) * solution 84 * solution 149 + (-1) * solution 32 * solution 150 + (1) * solution 84 * solution 150 + (-1) * solution 34 * solution 151 + (1) * solution 84 * solution 151 = 0 at h84
  have q84 := congrArg (fun a : ℝ => a*((Y 42).1-solution 84)) h84
  have h85 : F solution 166 = 0 := congrFun root.2 (166 : Fin 173)
  change (-1) * solution 23 * solution 149 + (1) * solution 85 * solution 149 + (-1) * solution 33 * solution 150 + (1) * solution 85 * solution 150 + (-1) * solution 35 * solution 151 + (1) * solution 85 * solution 151 = 0 at h85
  have q85 := congrArg (fun a : ℝ => a*((Y 42).2-solution 85)) h85
  have h86 : F solution 167 = 0 := congrFun root.2 (167 : Fin 173)
  change (-1) * solution 24 * solution 152 + (1) * solution 86 * solution 152 + (-1) * solution 26 * solution 153 + (1) * solution 86 * solution 153 + (-1) * solution 32 * solution 154 + (1) * solution 86 * solution 154 = 0 at h86
  have q86 := congrArg (fun a : ℝ => a*((Y 43).1-solution 86)) h86
  have h87 : F solution 168 = 0 := congrFun root.2 (168 : Fin 173)
  change (-1) * solution 25 * solution 152 + (1) * solution 87 * solution 152 + (-1) * solution 27 * solution 153 + (1) * solution 87 * solution 153 + (-1) * solution 33 * solution 154 + (1) * solution 87 * solution 154 = 0 at h87
  have q87 := congrArg (fun a : ℝ => a*((Y 43).2-solution 87)) h87
  have h88 : F solution 169 = 0 := congrFun root.2 (169 : Fin 173)
  change (-1) * solution 24 * solution 155 + (1) * solution 88 * solution 155 + (-1) * solution 34 * solution 156 + (1) * solution 88 * solution 156 + (-1) * solution 36 * solution 157 + (1) * solution 88 * solution 157 = 0 at h88
  have q88 := congrArg (fun a : ℝ => a*((Y 44).1-solution 88)) h88
  have h89 : F solution 170 = 0 := congrFun root.2 (170 : Fin 173)
  change (-1) * solution 25 * solution 155 + (1) * solution 89 * solution 155 + (-1) * solution 35 * solution 156 + (1) * solution 89 * solution 156 + (-1) * solution 37 * solution 157 + (1) * solution 89 * solution 157 = 0 at h89
  have q89 := congrArg (fun a : ℝ => a*((Y 44).2-solution 89)) h89
  have h90 : F solution 171 = 0 := congrFun root.2 (171 : Fin 173)
  change (-1) * solution 28 * solution 158 + (1) * solution 90 * solution 158 + (-1) * solution 30 * solution 159 + (1) * solution 90 * solution 159 + (-1) * solution 32 * solution 160 + (1) * solution 90 * solution 160 = 0 at h90
  have q90 := congrArg (fun a : ℝ => a*((Y 45).1-solution 90)) h90
  have h91 : F solution 172 = 0 := congrFun root.2 (172 : Fin 173)
  change (-1) * solution 29 * solution 158 + (1) * solution 91 * solution 158 + (-1) * solution 31 * solution 159 + (1) * solution 91 * solution 159 + (-1) * solution 33 * solution 160 + (1) * solution 91 * solution 160 = 0 at h91
  have q91 := congrArg (fun a : ℝ => a*((Y 45).2-solution 91)) h91
  linarith only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35, q36, q37, q38, q39, q40, q41, q42, q43, q44, q45, q46, q47, q48, q49, q50, q51, q52, q53, q54, q55, q56, q57, q58, q59, q60, q61, q62, q63, q64, q65, q66, q67, q68, q69, q70, q71, q72, q73, q74, q75, q76, q77, q78, q79, q80, q81, q82, q83, q84, q85, q86, q87, q88, q89, q90, q91]
#print axioms equilibrium
end
end Cover21
