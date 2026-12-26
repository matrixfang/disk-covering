import DiskCovering.N21.Exact.Taylor0
import DiskCovering.N21.Exact.Taylor12
import DiskCovering.N21.Exact.Taylor24
import DiskCovering.N21.Exact.Taylor36
import DiskCovering.N21.Exact.Taylor48
import DiskCovering.N21.Exact.Taylor60
import DiskCovering.N21.Exact.Taylor72
import DiskCovering.N21.Exact.Taylor84
import DiskCovering.N21.Exact.Taylor96
import DiskCovering.N21.Exact.Taylor108
import DiskCovering.N21.Exact.Taylor120
import DiskCovering.N21.Exact.Taylor132
import DiskCovering.N21.Exact.Taylor144
import DiskCovering.N21.Exact.Taylor156
import DiskCovering.N21.Exact.Taylor168
namespace Cover21.Newton
set_option maxHeartbeats 4000000
theorem residual : ‖F mid‖ ≤ 1/10^75 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact residual0
  · exact residual1
  · exact residual2
  · exact residual3
  · exact residual4
  · exact residual5
  · exact residual6
  · exact residual7
  · exact residual8
  · exact residual9
  · exact residual10
  · exact residual11
  · exact residual12
  · exact residual13
  · exact residual14
  · exact residual15
  · exact residual16
  · exact residual17
  · exact residual18
  · exact residual19
  · exact residual20
  · exact residual21
  · exact residual22
  · exact residual23
  · exact residual24
  · exact residual25
  · exact residual26
  · exact residual27
  · exact residual28
  · exact residual29
  · exact residual30
  · exact residual31
  · exact residual32
  · exact residual33
  · exact residual34
  · exact residual35
  · exact residual36
  · exact residual37
  · exact residual38
  · exact residual39
  · exact residual40
  · exact residual41
  · exact residual42
  · exact residual43
  · exact residual44
  · exact residual45
  · exact residual46
  · exact residual47
  · exact residual48
  · exact residual49
  · exact residual50
  · exact residual51
  · exact residual52
  · exact residual53
  · exact residual54
  · exact residual55
  · exact residual56
  · exact residual57
  · exact residual58
  · exact residual59
  · exact residual60
  · exact residual61
  · exact residual62
  · exact residual63
  · exact residual64
  · exact residual65
  · exact residual66
  · exact residual67
  · exact residual68
  · exact residual69
  · exact residual70
  · exact residual71
  · exact residual72
  · exact residual73
  · exact residual74
  · exact residual75
  · exact residual76
  · exact residual77
  · exact residual78
  · exact residual79
  · exact residual80
  · exact residual81
  · exact residual82
  · exact residual83
  · exact residual84
  · exact residual85
  · exact residual86
  · exact residual87
  · exact residual88
  · exact residual89
  · exact residual90
  · exact residual91
  · exact residual92
  · exact residual93
  · exact residual94
  · exact residual95
  · exact residual96
  · exact residual97
  · exact residual98
  · exact residual99
  · exact residual100
  · exact residual101
  · exact residual102
  · exact residual103
  · exact residual104
  · exact residual105
  · exact residual106
  · exact residual107
  · exact residual108
  · exact residual109
  · exact residual110
  · exact residual111
  · exact residual112
  · exact residual113
  · exact residual114
  · exact residual115
  · exact residual116
  · exact residual117
  · exact residual118
  · exact residual119
  · exact residual120
  · exact residual121
  · exact residual122
  · exact residual123
  · exact residual124
  · exact residual125
  · exact residual126
  · exact residual127
  · exact residual128
  · exact residual129
  · exact residual130
  · exact residual131
  · exact residual132
  · exact residual133
  · exact residual134
  · exact residual135
  · exact residual136
  · exact residual137
  · exact residual138
  · exact residual139
  · exact residual140
  · exact residual141
  · exact residual142
  · exact residual143
  · exact residual144
  · exact residual145
  · exact residual146
  · exact residual147
  · exact residual148
  · exact residual149
  · exact residual150
  · exact residual151
  · exact residual152
  · exact residual153
  · exact residual154
  · exact residual155
  · exact residual156
  · exact residual157
  · exact residual158
  · exact residual159
  · exact residual160
  · exact residual161
  · exact residual162
  · exact residual163
  · exact residual164
  · exact residual165
  · exact residual166
  · exact residual167
  · exact residual168
  · exact residual169
  · exact residual170
  · exact residual171
  · exact residual172

theorem remainder {x z : Z} (hx : x ∈ box) (hz : z ∈ box) :
    ‖F x - F z - J (x-z)‖ ≤ 1/10^55 * ‖x-z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact remainder0 hx hz
  · exact remainder1 hx hz
  · exact remainder2 hx hz
  · exact remainder3 hx hz
  · exact remainder4 hx hz
  · exact remainder5 hx hz
  · exact remainder6 hx hz
  · exact remainder7 hx hz
  · exact remainder8 hx hz
  · exact remainder9 hx hz
  · exact remainder10 hx hz
  · exact remainder11 hx hz
  · exact remainder12 hx hz
  · exact remainder13 hx hz
  · exact remainder14 hx hz
  · exact remainder15 hx hz
  · exact remainder16 hx hz
  · exact remainder17 hx hz
  · exact remainder18 hx hz
  · exact remainder19 hx hz
  · exact remainder20 hx hz
  · exact remainder21 hx hz
  · exact remainder22 hx hz
  · exact remainder23 hx hz
  · exact remainder24 hx hz
  · exact remainder25 hx hz
  · exact remainder26 hx hz
  · exact remainder27 hx hz
  · exact remainder28 hx hz
  · exact remainder29 hx hz
  · exact remainder30 hx hz
  · exact remainder31 hx hz
  · exact remainder32 hx hz
  · exact remainder33 hx hz
  · exact remainder34 hx hz
  · exact remainder35 hx hz
  · exact remainder36 hx hz
  · exact remainder37 hx hz
  · exact remainder38 hx hz
  · exact remainder39 hx hz
  · exact remainder40 hx hz
  · exact remainder41 hx hz
  · exact remainder42 hx hz
  · exact remainder43 hx hz
  · exact remainder44 hx hz
  · exact remainder45 hx hz
  · exact remainder46 hx hz
  · exact remainder47 hx hz
  · exact remainder48 hx hz
  · exact remainder49 hx hz
  · exact remainder50 hx hz
  · exact remainder51 hx hz
  · exact remainder52 hx hz
  · exact remainder53 hx hz
  · exact remainder54 hx hz
  · exact remainder55 hx hz
  · exact remainder56 hx hz
  · exact remainder57 hx hz
  · exact remainder58 hx hz
  · exact remainder59 hx hz
  · exact remainder60 hx hz
  · exact remainder61 hx hz
  · exact remainder62 hx hz
  · exact remainder63 hx hz
  · exact remainder64 hx hz
  · exact remainder65 hx hz
  · exact remainder66 hx hz
  · exact remainder67 hx hz
  · exact remainder68 hx hz
  · exact remainder69 hx hz
  · exact remainder70 hx hz
  · exact remainder71 hx hz
  · exact remainder72 hx hz
  · exact remainder73 hx hz
  · exact remainder74 hx hz
  · exact remainder75 hx hz
  · exact remainder76 hx hz
  · exact remainder77 hx hz
  · exact remainder78 hx hz
  · exact remainder79 hx hz
  · exact remainder80 hx hz
  · exact remainder81 hx hz
  · exact remainder82 hx hz
  · exact remainder83 hx hz
  · exact remainder84 hx hz
  · exact remainder85 hx hz
  · exact remainder86 hx hz
  · exact remainder87 hx hz
  · exact remainder88 hx hz
  · exact remainder89 hx hz
  · exact remainder90 hx hz
  · exact remainder91 hx hz
  · exact remainder92 hx hz
  · exact remainder93 hx hz
  · exact remainder94 hx hz
  · exact remainder95 hx hz
  · exact remainder96 hx hz
  · exact remainder97 hx hz
  · exact remainder98 hx hz
  · exact remainder99 hx hz
  · exact remainder100 hx hz
  · exact remainder101 hx hz
  · exact remainder102 hx hz
  · exact remainder103 hx hz
  · exact remainder104 hx hz
  · exact remainder105 hx hz
  · exact remainder106 hx hz
  · exact remainder107 hx hz
  · exact remainder108 hx hz
  · exact remainder109 hx hz
  · exact remainder110 hx hz
  · exact remainder111 hx hz
  · exact remainder112 hx hz
  · exact remainder113 hx hz
  · exact remainder114 hx hz
  · exact remainder115 hx hz
  · exact remainder116 hx hz
  · exact remainder117 hx hz
  · exact remainder118 hx hz
  · exact remainder119 hx hz
  · exact remainder120 hx hz
  · exact remainder121 hx hz
  · exact remainder122 hx hz
  · exact remainder123 hx hz
  · exact remainder124 hx hz
  · exact remainder125 hx hz
  · exact remainder126 hx hz
  · exact remainder127 hx hz
  · exact remainder128 hx hz
  · exact remainder129 hx hz
  · exact remainder130 hx hz
  · exact remainder131 hx hz
  · exact remainder132 hx hz
  · exact remainder133 hx hz
  · exact remainder134 hx hz
  · exact remainder135 hx hz
  · exact remainder136 hx hz
  · exact remainder137 hx hz
  · exact remainder138 hx hz
  · exact remainder139 hx hz
  · exact remainder140 hx hz
  · exact remainder141 hx hz
  · exact remainder142 hx hz
  · exact remainder143 hx hz
  · exact remainder144 hx hz
  · exact remainder145 hx hz
  · exact remainder146 hx hz
  · exact remainder147 hx hz
  · exact remainder148 hx hz
  · exact remainder149 hx hz
  · exact remainder150 hx hz
  · exact remainder151 hx hz
  · exact remainder152 hx hz
  · exact remainder153 hx hz
  · exact remainder154 hx hz
  · exact remainder155 hx hz
  · exact remainder156 hx hz
  · exact remainder157 hx hz
  · exact remainder158 hx hz
  · exact remainder159 hx hz
  · exact remainder160 hx hz
  · exact remainder161 hx hz
  · exact remainder162 hx hz
  · exact remainder163 hx hz
  · exact remainder164 hx hz
  · exact remainder165 hx hz
  · exact remainder166 hx hz
  · exact remainder167 hx hz
  · exact remainder168 hx hz
  · exact remainder169 hx hz
  · exact remainder170 hx hz
  · exact remainder171 hx hz
  · exact remainder172 hx hz

#print axioms residual
#print axioms remainder
end Cover21.Newton
