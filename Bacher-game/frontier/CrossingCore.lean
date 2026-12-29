import CrossingView
import FlowReplay

/-! Exact agreement for a moving interval, and propagation on
the preceding odd row. CaDiCaL supplied unit propagation hints.
These are checked as ordinary implication proofs by FlowReplay. -/
namespace BCert.CrossingTime
open Counterflow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem preserved (w : Surface) (r : View w) :
    w.E 0 1 24 ↔ w.E 0 3 24 := by
  apply Classical.byContradiction
  intro lost
  have a0 := r.main 0 1 23 1 rfl
  have a1 := r.shut 0 1 23 rfl
  have a2 := r.main 0 1 24 0 rfl
  have a3 := r.main 0 1 24 4 rfl
  have a4 := r.mixed 0 2 21 1 rfl
  have a5 := r.mixed 0 2 21 2 rfl
  have a6 := r.mixed 0 2 22 0 rfl
  have a7 := r.main 0 2 23 2 rfl
  have a8 := r.main 0 2 23 3 rfl
  have a9 := r.mixed 0 2 23 1 rfl
  have a10 := r.mixed 0 2 23 2 rfl
  have a11 := r.main 0 2 24 0 rfl
  have a12 := r.main 0 2 24 4 rfl
  have a13 := r.main 0 3 24 1 rfl
  have a14 := r.main 1 1 20 1 rfl
  have a15 := r.shut 1 1 20 rfl
  have a16 := r.main 1 1 21 0 rfl
  have a17 := r.main 1 1 22 2 rfl
  have a18 := r.main 1 1 22 4 rfl
  have a19 := r.shut 1 1 22 rfl
  have a20 := r.main 1 1 23 0 rfl
  have a21 := r.main 1 1 24 2 rfl
  have a22 := r.next 1 2 20 1 rfl
  have a23 := r.mixed 1 2 20 1 rfl
  have a24 := r.next 1 2 21 0 rfl
  have a25 := r.mixed 1 2 21 0 rfl
  have a26 := r.main 1 2 22 2 rfl
  have a27 := r.main 1 2 22 3 rfl
  have a28 := r.next 1 2 22 1 rfl
  have a29 := r.mixed 1 2 22 1 rfl
  have a30 := r.main 1 2 23 0 rfl
  have a31 := r.main 1 2 23 4 rfl
  have a32 := r.next 1 2 23 0 rfl
  have a33 := r.mixed 1 2 23 0 rfl
  have a34 := r.main 1 2 24 2 rfl
  have a35 := r.main 1 2 24 3 rfl
  have a36 := r.main 2 1 19 4 rfl
  have a37 := r.mixed 2 1 19 2 rfl
  have a38 := r.main 2 1 20 0 rfl
  have a39 := r.main 2 1 21 2 rfl
  have a40 := r.mixed 2 1 21 2 rfl
  have a41 := r.main 2 1 22 0 rfl
  have a42 := r.main 2 1 23 1 rfl
  have a43 := r.main 2 1 23 2 rfl
  have a44 := r.next 2 2 19 1 rfl
  have a45 := r.main 2 2 20 1 rfl
  have a46 := r.next 2 2 20 0 rfl
  have a47 := r.shut 2 2 20 rfl
  have a48 := r.main 2 2 21 0 rfl
  have a49 := r.next 2 2 21 2 rfl
  have a50 := r.shut 2 2 21 rfl
  have a51 := r.main 2 2 22 1 rfl
  have a52 := r.next 2 2 22 0 rfl
  have a53 := r.shut 2 2 22 rfl
  have a54 := r.main 2 2 23 1 rfl
  have a55 := r.next 2 2 23 2 rfl
  have a56 := r.shut 2 2 23 rfl
  have a57 := r.main 2 2 24 1 rfl
  have a58 := r.mixed 2 3 21 2 rfl
  have a59 := r.mixed 2 3 22 0 rfl
  have a60 := r.main 2 3 23 2 rfl
  have a61 := r.main 2 3 23 3 rfl
  have a62 := r.mixed 3 1 18 1 rfl
  have a63 := r.main 3 1 19 4 rfl
  have a64 := r.mixed 3 1 19 0 rfl
  have a65 := r.main 3 1 20 3 rfl
  have a66 := r.mixed 3 1 20 1 rfl
  have a67 := r.main 3 1 21 4 rfl
  have a68 := r.mixed 3 1 21 0 rfl
  have a69 := r.main 3 1 22 3 rfl
  have a70 := r.main 3 1 22 4 rfl
  have a71 := r.mixed 3 1 22 1 rfl
  have a72 := r.mixed 3 1 22 2 rfl
  have a73 := r.main 3 1 23 0 rfl
  have a74 := r.main 3 2 18 1 rfl
  have a75 := r.main 3 2 18 4 rfl
  have a76 := r.next 3 2 18 1 rfl
  have a77 := r.shut 3 2 18 rfl
  have a78 := r.main 3 2 19 0 rfl
  have a79 := r.next 3 2 19 0 rfl
  have a80 := r.shut 3 2 19 rfl
  have a81 := r.main 3 2 20 2 rfl
  have a82 := r.next 3 2 20 2 rfl
  have a83 := r.shut 3 2 20 rfl
  have a84 := r.main 3 2 21 0 rfl
  have a85 := r.next 3 2 21 0 rfl
  have a86 := r.shut 3 2 21 rfl
  have a87 := r.main 3 2 22 1 rfl
  have a88 := r.main 3 2 22 2 rfl
  have a89 := r.next 3 2 22 2 rfl
  have a90 := r.shut 3 2 22 rfl
  have a91 := r.main 3 2 23 0 rfl
  have a92 := r.main 3 2 24 1 rfl
  have a93 := r.main 3 2 24 2 rfl
  have a94 := r.shut 3 2 24 rfl
  have a95 := r.main 3 2 25 0 rfl
  have a96 := r.main 3 2 26 2 rfl
  have a97 := r.mixed 3 3 20 1 rfl
  have a98 := r.mixed 3 3 20 2 rfl
  have a99 := r.mixed 3 3 21 0 rfl
  have a100 := r.main 3 3 22 2 rfl
  have a101 := r.main 3 3 22 3 rfl
  have a102 := r.next 3 3 22 1 rfl
  have a103 := r.mixed 3 3 22 1 rfl
  have a104 := r.mixed 3 3 22 2 rfl
  have a105 := r.mixed 3 3 23 0 rfl
  have a106 := r.main 3 3 24 2 rfl
  have a107 := r.main 3 3 24 3 rfl
  have a108 := r.mixed 3 3 24 1 rfl
  have a109 := r.mixed 3 3 24 2 rfl
  have a110 := r.mixed 3 3 25 0 rfl
  have a111 := r.main 3 3 26 2 rfl
  have a112 := r.main 3 3 26 3 rfl
  have a113 := r.mixed 3 3 26 1 rfl
  have a114 := r.mixed 3 3 26 2 rfl
  have a115 := r.mixed 3 3 27 0 rfl
  have a116 := r.main 3 3 28 2 rfl
  have a117 := r.main 3 3 28 3 rfl
  have a118 := r.shut 4 2 18 rfl
  have a119 : ¬w.E 0 1 24 → ¬w.E 0 3 24 → False := fun n m => lost (iff_of_false n m)
  have a120 : w.E 0 1 24 → w.E 0 3 24 → False := fun n m => lost (iff_of_true n m)
  have a121 := r.invE 1 18 0 rfl
  have a122 := r.invD 1 18 0 rfl
  have a123 := r.invH 1 18 1 rfl
  have a124 := r.offD 1 19 rfl
  have a125 := r.offH 1 19 rfl
  have a126 := r.invE 1 20 0 rfl
  have a127 := r.invD 1 20 0 rfl
  have a128 := r.invH 1 20 1 rfl
  have a129 := r.offD 1 21 rfl
  have a130 := r.offH 1 21 rfl
  have a131 := r.invD 1 22 0 rfl
  have a132 := r.offE 1 23 rfl
  have a133 := r.invE 2 18 0 rfl
  have a134 := r.invD 2 18 0 rfl
  have a135 := r.offE 2 19 rfl
  have a136 := r.offD 2 19 rfl
  have a137 := r.offE 2 21 rfl
  have a138 := r.offD 2 21 rfl
  have a139 := r.offE 2 23 rfl
  have a140 := r.offE 2 25 rfl
  have a141 := r.invD 3 20 0 rfl
  have a142 := r.offD 3 21 rfl
  have a143 := r.offH 3 21 rfl
  have a144 := r.invD 3 22 0 rfl
  have a145 := r.invH 3 22 1 rfl
  have a146 := r.offD 3 23 rfl
  have a147 := r.offH 3 23 rfl
  have a148 := r.invD 3 24 0 rfl
  have a149 := r.offD 3 25 rfl
  have a150 := r.offH 3 25 rfl
  have a151 := r.invD 3 26 0 rfl
  have a152 := r.offD 3 27 rfl
  have a153 := r.offH 3 27 rfl
  rebuild_local w r [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76, a77, a78, a79, a80, a81, a82, a83, a84, a85, a86, a87, a88, a89, a90, a91, a92, a93, a94, a95, a96, a97, a98, a99, a100, a101, a102, a103, a104, a105, a106, a107, a108, a109, a110, a111, a112, a113, a114, a115, a116, a117, a118, a119, a120, a121, a122, a123, a124, a125, a126, a127, a128, a129, a130, a131, a132, a133, a134, a135, a136, a137, a138, a139, a140, a141, a142, a143, a144, a145, a146, a147, a148, a149, a150, a151, a152, a153]
  "0 1 1 20
1 1 1 20
0 1 1 21
0 0 2 22
0 1 1 22
1 1 1 22
0 0 1 23
1 0 1 23
0 0 2 23
0 1 1 23
0 0 1 24
0 0 2 24
0 1 1 24
2 1 2 20
1 1 2 20
1 0 2 21
0 1 2 21
2 1 2 21
1 1 2 21
1 0 2 22
0 1 2 22
2 1 2 22
1 1 2 22
1 0 2 23
0 1 2 23
2 1 2 23
1 1 2 23
0 0 3 24
0 1 2 24
0 1 3 24
0 2 1 19
1 2 1 19
0 2 1 20
0 2 1 21
1 2 1 21
0 2 1 22
0 2 1 23
2 2 2 19
0 2 2 20
2 2 2 20
1 2 2 20
0 2 2 21
2 2 2 21
1 2 2 21
0 2 2 22
2 2 2 22
1 2 2 22
0 2 2 23
2 2 2 23
1 2 2 23
0 2 2 24
1 2 3 21
0 2 3 22
1 2 3 22
0 2 3 23
1 3 1 18
0 3 1 19
1 3 1 19
0 3 1 20
1 3 1 20
0 3 1 21
1 3 1 21
0 3 1 22
1 3 1 22
0 3 1 23
0 3 2 18
2 3 2 18
1 3 2 18
0 3 2 19
2 3 2 19
1 3 2 19
0 3 2 20
2 3 2 20
1 3 2 20
0 3 2 21
2 3 2 21
1 3 2 21
0 3 2 22
2 3 2 22
1 3 2 22
0 3 2 23
0 3 2 24
1 3 2 24
0 3 2 25
0 3 2 26
1 3 3 20
0 3 3 21
1 3 3 21
0 3 3 22
2 3 3 22
1 3 3 22
0 3 3 23
1 3 3 23
0 3 3 24
1 3 3 24
0 3 3 25
1 3 3 25
0 3 3 26
1 3 3 26
0 3 3 27
1 3 3 27
0 3 3 28
0 4 1 18
2 4 1 18
1 4 1 18
2 4 1 19
1 4 1 19
0 4 1 20
2 4 1 20
1 4 1 20
2 4 1 21
1 4 1 21
2 4 1 22
1 4 1 22
0 4 1 23
0 4 2 18
2 4 2 18
1 4 2 18
0 4 2 19
2 4 2 19
0 4 2 21
2 4 2 21
0 4 2 22
0 4 2 23
0 4 2 24
0 4 2 25
2 4 3 20
1 4 3 20
2 4 3 21
1 4 3 21
0 4 3 22
2 4 3 22
1 4 3 22
2 4 3 23
1 4 3 23
2 4 3 24
1 4 3 24
2 4 3 25
1 4 3 25
2 4 3 26
1 4 3 26
2 4 3 27
1 4 3 27"
  "20 19 13
21 15
22 20 24 12 14 22
23 23 21
24 35 31
25 37 31
26 38 42 44 30 6
27 7 17
28 39 17
29 51 47
30 53 47
31 22 56 16 46 54
32 55 23
33 59 55
34 65 1
35 3
36 4 66 0 2 40
37 5 9
38 49 9
39 11
40 18 72 8 10 56
41 19 25
42 79 27
43 79 29
44 34 84 26 36
45 36 84 86 28 32
46 33 41
47 37 41
48 91 43
49 91 45
50 48 94 40 44 58
51 59 49
52 50 96 42 52
53 52 96 98 44 48
54 49 57
55 53 57
56 83 61
57 115 63
58 64 116 60 62 88
59 65 67
60 123 69
61 70 124 66 68 100
62 129 73
63 71 73
64 139 75
65 143 77
66 78 144 74 80
67 81
68 82 148 76 80 108
69 79 85
70 87
71 155 89
72 90 156 84 92
73 93
74 161 95
75 91 97
76 99
77 163 101
78 175 103
79 106 178 180 102 104
80 105 109
81 107 109
82 207 111
83 155 113
84 114 210 212 110 112
85 115 117
86 217 119
87 163 121
88 122 220 222 118 120
89 123 125
90 167 125
91 225 127
92 227 127
93 128 228 124 126 168
94 231 131
95 173 131
96 233 133
97 135
98 136 236 130 134 176
99 138 238 132 140
100 141
101 137 143
102 139 145
103 147
104 148 240 142 146 186
105 150 242 144 152
106 153
107 245 155
108 149 155
109 151 157
110 159
111 160 246 154 158 194
112 249 163
113 161 163
114 165
115 166 250 162 164 202
116 167 169
117 253 171
118 255 171
119 174 256 258 170 172
120 173 177
121 175 177
122 263 179
123 263 181
124 265 181
125 184 266 268 180 182
126 183 187
127 185 187
128 271 189
129 273 189
130 192 274 276 188 190
131 191 195
132 193 195
133 279 197
134 281 197
135 200 282 284 196 198
136 199 203
137 201 203
138 235
139 20 54
140 21 55
141 204 244
142 206 208
143 205 209
144 211
145 213
146 214 248
147 216 218
148 215 219
149 221
150 223
151 224 226
152 229
153 230 260
154 232 234
155 237
156 239
157 241
158 243
159 247
160 251
161 252 254
162 257
163 259
164 262 264
165 261 265
166 267
167 269
168 270 272
169 275
170 277
171 278 280
172 283
173 285"
  "4 20 24 12 22 1 2
4 4 66 0 40 15 16
4 18 72 8 56 19 20
4 82 148 76 108 47 48
4 136 236 130 176 77 78
4 148 240 142 186 83 84
4 160 246 154 194 90 91
4 166 250 162 202 94 95
1 232 118 134
1 133 162 76
1 138 136 163 80 79
1 75 164 44
1 145 164 82
1 78 166 165 47 46
1 27 167 22
1 29 167 23
1 85 167 49
1 150 138 166 86 85
1 157 171 89
1 90 172 170 53 52
1 43 173 28
1 45 173 29
1 97 173 55
2 203 196 153 152 116 117 115
2 195 188 150 149 111 112 110
2 187 180 147 146 106 107 105
2 177 170 143 142 100 101 99
1 31 170 168 4 5 24
1 17 181 174 175 7 8 6
1 59 176 175 56 182 13 31 119 33 3 10 35 11
1 47 176 174 9 10 32
2 54 56 184 182 119 11 3
2 19 55 120 12 0 21 154
1 41 170 169 50 26 27 25
1 127 71 72 131
2 161 202 183 175 187 140 188 132 54 30 18 34 185 186 93 156 161 42 70 96 73
1 171 97 98 141
1 177 190 180
2 125 202 140 130 129 69 70 161 67 92 68 126 66 128 127
1 181 103 104 144
1 187 193 179
2 109 131 142 143 190 193 74 133 145 144 102 75 99 58 60 61 59
3 56 72 8 185 156 186
1 57 176 175 56 34 35 33
2 65 202 187 197 188 132 140 130 129 192 14 39 155 17 196 42 43 73 96 161 57 67 92 41 126 40 128 68 127 66
3 148 108 82 194 137 159 157 45
1 189 108 109 148
1 195 200 178
1 202 139 201 194 137 191 135 125 124 189 198 160 63 87 88 121 159 123 81 122 158 62 195 64 199 37 36 51 65 38
1 196 202 177
1 279 203 113
1 281 203 114
0 204 205 151"

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem carried (w : Surface) (r : View w) (hit : w.E 1 1 22) :
    w.E 1 3 24 := by
  apply Classical.byContradiction
  intro lost
  have a0 := r.main 1 1 20 1 rfl
  have a1 := r.shut 1 1 20 rfl
  have a2 := r.main 1 1 21 0 rfl
  have a3 := r.main 1 1 22 2 rfl
  have a4 := r.main 1 1 22 4 rfl
  have a5 := r.mixed 1 2 20 1 rfl
  have a6 := r.mixed 1 2 21 0 rfl
  have a7 := r.main 1 2 22 2 rfl
  have a8 := r.main 1 2 22 3 rfl
  have a9 := r.mixed 1 2 22 1 rfl
  have a10 := r.main 1 2 23 0 rfl
  have a11 := r.main 2 1 19 4 rfl
  have a12 := r.mixed 2 1 19 2 rfl
  have a13 := r.main 2 1 20 0 rfl
  have a14 := r.main 2 1 21 4 rfl
  have a15 := r.next 2 2 19 1 rfl
  have a16 := r.main 2 2 20 1 rfl
  have a17 := r.next 2 2 20 0 rfl
  have a18 := r.shut 2 2 20 rfl
  have a19 := r.main 2 2 21 0 rfl
  have a20 := r.next 2 2 21 2 rfl
  have a21 := r.shut 2 2 21 rfl
  have a22 := r.next 2 2 22 0 rfl
  have a23 := r.shut 2 2 22 rfl
  have a24 := r.main 2 2 23 1 rfl
  have a25 := r.main 2 2 23 2 rfl
  have a26 := r.mixed 2 3 21 2 rfl
  have a27 := r.mixed 2 3 22 0 rfl
  have a28 := r.main 2 3 23 2 rfl
  have a29 := r.main 2 3 23 3 rfl
  have a30 := r.mixed 3 1 18 1 rfl
  have a31 := r.main 3 1 19 4 rfl
  have a32 := r.mixed 3 1 19 0 rfl
  have a33 := r.main 3 1 20 3 rfl
  have a34 := r.main 3 2 18 1 rfl
  have a35 := r.main 3 2 18 4 rfl
  have a36 := r.next 3 2 18 1 rfl
  have a37 := r.shut 3 2 18 rfl
  have a38 := r.main 3 2 19 0 rfl
  have a39 := r.next 3 2 19 0 rfl
  have a40 := r.shut 3 2 19 rfl
  have a41 := r.main 3 2 20 2 rfl
  have a42 := r.next 3 2 20 2 rfl
  have a43 := r.shut 3 2 20 rfl
  have a44 := r.main 3 2 21 0 rfl
  have a45 := r.next 3 2 21 0 rfl
  have a46 := r.shut 3 2 21 rfl
  have a47 := r.main 3 2 22 1 rfl
  have a48 := r.main 3 2 22 2 rfl
  have a49 := r.next 3 2 22 2 rfl
  have a50 := r.shut 3 2 22 rfl
  have a51 := r.main 3 2 23 0 rfl
  have a52 := r.mixed 3 3 20 1 rfl
  have a53 := r.mixed 3 3 20 2 rfl
  have a54 := r.mixed 3 3 21 0 rfl
  have a55 := r.main 3 3 22 2 rfl
  have a56 := r.main 3 3 22 3 rfl
  have a57 := r.next 3 3 22 1 rfl
  have a58 := r.mixed 3 3 22 1 rfl
  have a59 := r.mixed 3 3 22 2 rfl
  have a60 := r.mixed 3 3 23 0 rfl
  have a61 := r.main 3 3 24 2 rfl
  have a62 := r.main 3 3 24 3 rfl
  have a63 := r.mixed 3 3 24 1 rfl
  have a64 := r.mixed 3 3 24 2 rfl
  have a65 := r.mixed 3 3 25 0 rfl
  have a66 := r.main 3 3 26 2 rfl
  have a67 := r.main 3 3 26 3 rfl
  have a68 := r.shut 4 2 18 rfl
  have a69 : ¬w.E 1 1 22 → False := fun n => n hit
  have a70 : w.E 1 3 24 → False := lost
  have a71 := r.invE 1 18 0 rfl
  have a72 := r.invD 1 18 0 rfl
  have a73 := r.invH 1 18 1 rfl
  have a74 := r.offD 1 19 rfl
  have a75 := r.offH 1 19 rfl
  have a76 := r.invE 2 18 0 rfl
  have a77 := r.invD 2 18 0 rfl
  have a78 := r.offE 2 19 rfl
  have a79 := r.offD 2 19 rfl
  have a80 := r.offE 2 21 rfl
  have a81 := r.offD 2 21 rfl
  have a82 := r.offE 2 23 rfl
  have a83 := r.invD 3 20 0 rfl
  have a84 := r.offD 3 21 rfl
  have a85 := r.offH 3 21 rfl
  have a86 := r.invD 3 22 0 rfl
  have a87 := r.invH 3 22 1 rfl
  have a88 := r.offD 3 23 rfl
  have a89 := r.offH 3 23 rfl
  have a90 := r.invD 3 24 0 rfl
  have a91 := r.offD 3 25 rfl
  have a92 := r.offH 3 25 rfl
  rebuild_local w r [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76, a77, a78, a79, a80, a81, a82, a83, a84, a85, a86, a87, a88, a89, a90, a91, a92]
  "0 1 1 20
1 1 1 20
0 1 1 21
0 1 1 22
1 1 2 20
0 1 2 21
1 1 2 21
0 1 2 22
1 1 2 22
0 1 2 23
0 1 3 24
0 2 1 19
1 2 1 19
0 2 1 20
0 2 1 21
2 2 2 19
0 2 2 20
2 2 2 20
1 2 2 20
0 2 2 21
2 2 2 21
1 2 2 21
0 2 2 22
2 2 2 22
1 2 2 22
0 2 2 23
1 2 3 21
0 2 3 22
1 2 3 22
0 2 3 23
1 3 1 18
0 3 1 19
1 3 1 19
0 3 1 20
0 3 2 18
2 3 2 18
1 3 2 18
0 3 2 19
2 3 2 19
1 3 2 19
0 3 2 20
2 3 2 20
1 3 2 20
0 3 2 21
2 3 2 21
1 3 2 21
0 3 2 22
2 3 2 22
1 3 2 22
0 3 2 23
1 3 3 20
0 3 3 21
1 3 3 21
0 3 3 22
2 3 3 22
1 3 3 22
0 3 3 23
1 3 3 23
0 3 3 24
1 3 3 24
0 3 3 25
1 3 3 25
0 3 3 26
0 4 1 18
2 4 1 18
1 4 1 18
2 4 1 19
1 4 1 19
0 4 2 18
2 4 2 18
1 4 2 18
0 4 2 19
2 4 2 19
0 4 2 21
2 4 2 21
0 4 2 22
0 4 2 23
2 4 3 20
1 4 3 20
2 4 3 21
1 4 3 21
0 4 3 22
2 4 3 22
1 4 3 22
2 4 3 23
1 4 3 23
2 4 3 24
1 4 3 24
2 4 3 25
1 4 3 25"
  "20 27 1
21 3
22 4 28 0 2 14
23 5 7
24 19 7
25 35 9
26 12 40 42 8 10
27 11 15
28 13 15
29 47 17
30 18 50 14 16 20
31 39 23
32 65 25
33 26 66 22 24 44
34 51 29
35 77 31
36 81 33
37 34 82 30 36
38 37
39 38 86 32 36 58
40 35 41
41 43
42 46 94 40 48
43 49
44 99 51
45 45 51
46 105 53
47 56 108 110 52 54
48 55 59
49 57 59
50 129 61
51 93 63
52 64 132 134 60 62
53 65 67
54 137 69
55 103 69
56 139 71
57 73
58 74 142 68 72 106
59 76 144 70 78
60 79
61 75 81
62 77 83
63 85
64 86 146 80 84 116
65 88 148 82 90
66 91
67 151 93
68 87 93
69 89 95
70 97
71 98 152 92 96 124
72 155 101
73 157 101
74 104 158 160 100 102
75 103 107
76 105 107
77 165 109
78 165 111
79 167 111
80 114 168 170 110 112
81 113 117
82 115 117
83 173 119
84 175 119
85 122 176 178 118 120
86 121 125
87 123 125
88 141
89 6
90 21
91 126 150
92 128 130
93 127 131
94 133
95 135
96 136 162
97 138 140
98 143
99 145
100 147
101 149
102 153
103 154 156
104 159
105 161
106 164 166
107 163 167
108 169
109 171
110 172 174
111 177
112 179"
  "4 4 28 0 14 1 2
4 38 86 32 58 18 19
4 74 142 68 106 37 38
4 86 146 80 116 43 44
4 98 152 92 124 50 51
1 5 69 3
1 19 69 4
1 138 68 77
1 71 100 36
1 76 79 101 40 39
1 31 102 15
1 83 102 42
1 34 104 103 18 17
1 9 105 5
1 41 105 20
1 88 81 104 46 45
1 95 108 49
1 46 109 107 23 22
1 17 110 9
2 125 118 92 91 66 67 65
1 15 107 106 21 7 8 6
1 50 113 99 111 70 10
1 29 114 14
1 99 114 24
1 45 114 25
1 0 115 98 113 93
1 27 118 0
2 117 110 89 88 61 62 60
1 101 52 53 83
1 107 121 85 84 55 56 54
2 167 86 80 122 78 59 87 120 76 96 34 41 95
1 93 75 74 117 119 80 122 78 121 85 84 31 47 48 71 73 72 30 32 12 33 13 11 123 86 57 58 120 96 16 41 94 95 28 29 35 27 54 26
1 124 124 82 116 97
1 118 125 112
1 173 126 63
1 175 126 64
0 127 128 90"

#print axioms preserved
#print axioms carried
end BCert.CrossingTime
