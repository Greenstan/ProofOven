" ProofOven syntax file for Vim / Neovim
" Mirrors editors/vscode/syntaxes/oven.tmLanguage.json (checked by editors/test/check-vim.mjs).
"
" Vim gives `syn keyword` priority over matches/regions starting at the same column, and among
" matches/regions the one defined LAST wins. Words that open a context (threat, assuming,
" requires, claim, import, refine) are therefore regions/matches rather than keywords.
if exists("b:current_syntax")
  finish
endif

syn sync fromstart

" ---- plain keywords ------------------------------------------------------------------------------
syn keyword ovenDecl level module secparam const type field struct enum algebra sbox impl stub oracle assumption functionality protocol zk_tx contract game simulator scenario detector attack_model test property bench lemma theorem sketch
syn keyword ovenKeyword fn if then else match for while loop break continue in return verify abort send recv let mut round phase party parties on case using with replace step state leakage input inputs output leak deliver require realizes oracles channels public private bound check_bound by loss declassify erase discard apply ctrl adjoint measure measure_proj where decreases expected_iters expect attack print log assert yield time bigo plot proof cohort on_heal law properties view forbid min_bits synthesize realizing network forward inject when vary size into as max threshold
syn keyword ovenOperatorWord and or not inter union tensor after clmul forall exists
syn keyword ovenBool true false empty_set
syn keyword ovenBuiltin chunks flatten reshape rotl rotr map2d map_deep transpose det

" ---- base matches --------------------------------------------------------------------------------
syn match ovenAttr /@[A-Za-z_][A-Za-z0-9_]*/
" Order matters: a later match wins at the same column, so longer operators come after shorter ones.
syn match ovenOp /<<<\|>>>\|<<\|>>\|\^\^\|||\|&&\|<=\|>=\|==\|!=\|\.\.=\|\.\.\|\^\||\|&\|\~/
syn match ovenArrow /<==>\|==>\|->\|=>\|\~>\|\~=_c\>\|\~=_s\>\|≈_c\>\|≈_s\>\|\~=\|≈\|===\|≡\|<-\|→/
syn match ovenSample /<-\$/
syn match ovenPipe /|>/
syn match ovenCompoundAssign /\<xor=\|<<=\|>>=\|+=\|-=\|\*=\|\/=\|%=\|&=\||=/
syn match ovenNumber /\<0x[0-9A-Fa-f_]\+\(:[0-9]\+\)\?\>/
syn match ovenNumber /\<0b[01_]\+\(:[0-9]\+\)\?\>/
syn match ovenNumber /\<[0-9][0-9_]*\(\.[0-9_]\+\)\?\(:[0-9]\+\)\?\>/
syn match ovenFunc /\<[A-Za-z_][A-Za-z0-9_]*\s*(/me=e-1
syn match ovenOperatorWord /\<xor\>/
syn match ovenCompoundAssign /\<xor=/
syn match ovenType /\<\(Bits\|Byte\|Word\|Nat\|Int\|Bool\|Str\|Real\|Complex\|Float\|FixedPoint\|Field\|Matrix\|Qubit\|QReg\|Share\|Circuit\|GF\|PrimeOrderGroup\|PartyView\|RandomOracle\|L0\|L1\|L2\|L3\)\>/
syn match ovenType /\<\(Z\|F\)_[0-9a-zA-Z]\+\>/
syn match ovenType /\<Z\ze\s*(/

" Context-opening words outside their context (e.g. `requires delta >= 1`)
syn match ovenKeyword /\<\(threat\|assuming\|requires\|claim\|import\|admit\)\>/
syn match ovenDecl /\<\(refine\|scheme\)\>/

" ---- models, Adv / Pr --------------------------------------------------------------------------------
syn match ovenModel /\<\(ROM\|QROM\|AGM\|GGM\|LazyRO\)\ze\s*(/
syn match ovenBuiltin /\<Pr\ze\s*\[/
syn match ovenBuiltin /\<Adv\ze\s*(/

" ---- namespaces: Curve.P192, ZKP.HVZK, TLP.lock(...) (not after a `.`) ----------------------------------
syn match ovenNamespace /\%([[:alnum:]_.]\)\@<!\u\w*\ze\.\h/
syn match ovenMember /\%(\%([[:alnum:]_.]\)\@<!\u\w*\.\)\@<=\u\w*\>\%(\s*(\|\.\)\@!/

" ---- declaration names --------------------------------------------------------------------------------
syn match ovenTheoremName /\%(\<\(theorem\|lemma\)\s\+\)\@<=\h\w*/
syn match ovenTypeDeclName /\%(\<\(module\|protocol\|functionality\|simulator\|scenario\|scheme\|struct\|enum\|assumption\|contract\|zk_tx\|detector\|attack_model\|algebra\)\s\+\)\@<=\h\w*/
syn match ovenParam /\%(\<secparam\s\+\)\@<=\h\w*/

" ---- indented shorthand scheme method heads: `  encrypt(pt: Z_26[*], k: Z_26) -> Z_26[*]:` --------------
syn match ovenFunc /^[ \t]\+\zs\%(\%(if\|else\|while\|for\|match\|loop\|return\|verify\|assert\|require\|abort\|fn\|let\|mut\|on\|on_heal\|case\|phase\|round\|party\|attack\|test\|property\|bench\|game\|scheme\|protocol\|functionality\|simulator\|scenario\|theorem\|lemma\|reduction\|struct\|enum\|module\|impl\|stub\|oracle\|assumption\|algebra\|sbox\|zk_tx\|contract\|detector\|attack_model\|refine\|sketch\|when\|with\|using\|by\|claim\|assuming\|requires\|threat\|import\|admit\)\>\)\@![A-Za-z_][A-Za-z0-9_]*\ze\s*(\%([^()]\|([^()]*)\)*)\s*\%(->[^:{]*\)\=\s*[:{]/

" ---- proofs --------------------------------------------------------------------------------------------
syn match ovenStrategy /\%(\<by\s\+\)\@<=\(reduce\|egg\|canonicalize\|hybrid\|bad_event\|h_coeff\|indiff\|agm\|ggm\|stat_tvd\|renyi\|qrom_o2h\|forking\|tree_forking\|induct\|sim_synth\|admit\|lean\)\>/
syn match ovenAssumption /\%(\<by\s\+reduce\s\+\)\@<=\h\w*\%(\.\h\w*\)*/
syn match ovenReduction /\%(\<using\s\+\)\@<=\h\w*\%(\.\h\w*\)*\%([[:alnum:]_.]\|\s*=\)\@!/
syn match ovenGame /\%(\~>\s*\)\@<=\h\w*/
syn match ovenGame /\%(\<game\s\+\)\@<=\h\w*/
syn match ovenGame /\<\(Real\|Ideal\)\ze\s*(/
syn match ovenGame /^\s*\zs\%(\%(Real\|Ideal\|Hyb\)\w*\|[HG]\d\w*\)\ze\s*\%(\/\/.*\)\=$/
syn match ovenModifier /\%(\<case\s\+\)\@<=\(honest\|corrupt\)\>/

" ---- parenthesised arguments inside contexts are ordinary expressions -----------------------------------
syn region ovenParen matchgroup=ovenParenDelim start=/(/ end=/)/ contained contains=@ovenTop

" ---- `assuming DDH(G), PRF(SHA256)` / `requires ZKP.KnowledgeSoundness` -----------------------------------
syn match ovenAssumptionName /\<\h\w*\%(\.\h\w*\)*/ contained
syn region ovenAssume keepend matchgroup=ovenKeyword start=/\<assuming\>\|\<requires\>\ze\s\+\u/ end=/$\|\ze\/\// oneline contains=ovenParen,ovenAssumptionName,ovenOp,ovenPipe

" ---- `Adv(DDH(G))` ------------------------------------------------------------------------------------
syn region ovenAdv matchgroup=ovenParenDelim start=/\%(\<Adv\s*\)\@<=(/ end=/)/ contains=ovenParen,ovenAssumptionName,ovenString,ovenOp

" ---- `claim: Real_X ~= Ideal_Y` / `claim: Proto realizes F` / `claim: S is Notion` ----------------------
syn match ovenClaimGame /\<\h\w*\>/ contained
syn match ovenClaimRealizes /\<realizes\>/ contained
syn match ovenFunctionality /\%(\<realizes\s\+\)\@<=\h\w*/ contained
syn match ovenClaimRealizes /\<is\>\ze\s\+\h/ contained
syn match ovenAssumption /\%(\<is\s\+\)\@<=\h\w*\%(\.\h\w*\)*/ contained
syn match ovenClaimPr /\<Pr\ze\s*\[/ contained
syn match ovenClaimAdv /\<Adv\ze\s*(/ contained
syn region ovenClaim keepend matchgroup=ovenKeyword start=/\<claim\>\ze\s*:/ end=/$\|\ze\/\// oneline contains=ovenClaimGame,ovenClaimRealizes,ovenFunctionality,ovenAssumption,ovenClaimPr,ovenClaimAdv,ovenAdv,ovenParen,ovenOp,ovenArrow,ovenPipe,ovenNumber

" ---- `reduction Red_X(ch) for DDH(G):` ------------------------------------------------------------------
syn match ovenReductionName /\%(\<reduction\s\+\)\@<=\h\w*/ contained
syn region ovenReductionFor keepend matchgroup=ovenKeyword start=/\<for\>/ end=/$\|\ze\/\/\|\ze:\|\ze{/ oneline contained contains=ovenParen,ovenAssumptionName,ovenOp,ovenPipe
syn region ovenReductionDecl keepend matchgroup=ovenDecl start=/\<reduction\>\ze\s\+\h/ end=/$\|\ze\/\/\|\ze:\|\ze{/ oneline contains=ovenReductionName,ovenParen,ovenReductionFor

" ---- `scheme MyShift(n: Nat = 26) is SymEnc + MAC:` -----------------------------------------------------
syn match ovenTypeDeclName /\%(\<scheme\s\+\)\@<=\h\w*/ contained
syn match ovenType /\<\(SymEnc\|PKE\|KEM\|Sig\|MAC\|Hash\|Codec\|BlockCipher\|Commitment\)\>/ contained
syn region ovenSchemeIs matchgroup=ovenKeyword start=/\<is\>/ end=/$\|\ze\/\/\|\ze:\|\ze{/ oneline contained contains=ovenType
syn region ovenSchemeDecl matchgroup=ovenDecl start=/\<scheme\>\ze\s\+\h/ end=/$\|\ze\/\/\|\ze:\|\ze{/ oneline contains=ovenTypeDeclName,ovenParen,ovenSchemeIs

" ---- `threat <free text>` -------------------------------------------------------------------------------
syn match ovenThreatClass /\<\(PPT\|QPT\|unbounded\)\>/ contained
syn match ovenThreatMode /\<\(semi-honest\|honest-but-curious\|malicious\|covert\|passive\|active\|static\|adaptive\|Mobile\)\>/ contained
syn match ovenThreatThreshold /\<[0-9]\+-of-[0-9]\+\>/ contained
syn match ovenThreatIn /\<in\>/ contained
syn match ovenThreatColon /\%(\<threat\s*\)\@<=:/ contained
syn region ovenThreat matchgroup=ovenKeyword start=/\<threat\>/ end=/$\|\ze\/\// oneline contains=ovenThreatColon,ovenThreatClass,ovenThreatMode,ovenThreatThreshold,ovenThreatIn,ovenModel,ovenNumber

" ---- `import std.crypto.SHA256` / `import std.assump.{DDH, DLOG}` ------------------------------------------
syn match ovenImportFn /\<[a-z_]\w*\>/ contained
syn match ovenImportNs /\<\u\w*\>/ contained
syn match ovenImportNs /\<\h\w*\ze\s*\./ contained
syn match ovenAssumptionName2 /\<\h\w*\>/ contained
syn region ovenImportAssump matchgroup=ovenImportNs start=/\<assump\ze\s*\./ end=/$\|\ze\/\// oneline contained contains=ovenAssumptionName2
syn region ovenImport keepend matchgroup=ovenKeyword start=/\<import\>/ end=/$\|\ze\/\// oneline contains=ovenImportFn,ovenImportNs,ovenImportAssump

" ---- `refine <theorem>:` block (until a line indented no deeper than `refine`) -------------------------------
syn match ovenRefineTheorem /\%(\<refine\s\+\)\@<=\h\w*/ contained
syn match ovenRefineParam /\<\h\w*\ze\s*=\%(=\)\@!/ contained
syn match ovenRefineField /^\s*\zs\h\w*\ze\s*:\%(:\)\@!/ contained
syn match ovenRefineModifier /\<\(classical\|quantum\|pq\)\>\ze\s\+[0-9]/ contained
syn match ovenRefineUnit /\%([0-9]\s\+\)\@<=bits\=\>/ contained
syn match ovenRefineMetric /\<\(br-fixed\|mw-workfactor\)\>/ contained
syn match ovenRefineAssign /=\%(=\)\@!/ contained
syn match ovenEstimatorAssump /^\s*\zs\h[[:alnum:]_.]*\ze([^)]*)\s*=\s*\h[[:alnum:]_/]*\s*\%(\/\/.*\)\=$/ contained
syn match ovenEstimatorName /\%(^\s*\h[[:alnum:]_.]*([^)]*)\s*=\s*\)\@<=\h[[:alnum:]_/]*\ze\s*\%(\/\/.*\)\=$/ contained
syn region ovenRefine matchgroup=ovenDecl start=/^\z([ \t]*\)refine\>/ end=/^\%(\z1[ \t]\+\S\)\@!\ze[ \t]*\S/ contains=ovenRefineTheorem,ovenRefineAssign,ovenRefineParam,ovenRefineField,ovenRefineModifier,ovenRefineUnit,ovenRefineMetric,ovenEstimatorAssump,ovenEstimatorName,@ovenTop

" ---- strings & comments (defined last so they win) --------------------------------------------------------
syn match ovenHexDigits /[0-9A-Fa-f_]\+/ contained
syn region ovenHexString matchgroup=ovenString start=/\<\(hex\|HEX\)"/ end=/"/ contains=ovenHexDigits
syn region ovenString start=/"/ skip=/\\./ end=/"/
syn match ovenComment "//.*$"
syn region ovenComment start="/\*" end="\*/"

syn cluster ovenTop contains=ovenDecl,ovenKeyword,ovenOperatorWord,ovenBool,ovenType,ovenBuiltin,ovenAttr,ovenSample,ovenArrow,ovenOp,ovenPipe,ovenCompoundAssign,ovenNumber,ovenFunc,ovenModel,ovenNamespace,ovenMember,ovenTheoremName,ovenTypeDeclName,ovenParam,ovenStrategy,ovenAssumption,ovenReduction,ovenReductionDecl,ovenSchemeDecl,ovenGame,ovenModifier,ovenParen,ovenAssume,ovenAdv,ovenClaim,ovenThreat,ovenImport,ovenHexString,ovenString,ovenComment

" ---- highlight links (scope -> group mapping documented in editors/README.md) ---------------------------------
hi def link ovenDecl Keyword
hi def link ovenKeyword Keyword
hi def link ovenOperatorWord Operator
hi def link ovenBool Boolean
hi def link ovenType Type
hi def link ovenBuiltin Function
hi def link ovenAttr PreProc
hi def link ovenSample Special
hi def link ovenArrow Operator
hi def link ovenOp Operator
hi def link ovenPipe Operator
hi def link ovenCompoundAssign Operator
hi def link ovenNumber Number
hi def link ovenFunc Function
hi def link ovenHexString String
hi def link ovenHexDigits Number
hi def link ovenString String
hi def link ovenComment Comment
" contextual groups
hi def link ovenStrategy Special
hi def link ovenAssumption Structure
hi def link ovenAssumptionName Structure
hi def link ovenAssumptionName2 Structure
hi def link ovenEstimatorAssump Structure
hi def link ovenReduction Function
hi def link ovenReductionName Function
hi def link ovenTheoremName Function
hi def link ovenRefineTheorem Function
hi def link ovenImportFn Function
hi def link ovenGame Identifier
hi def link ovenClaimGame Identifier
hi def link ovenTypeDeclName Type
hi def link ovenFunctionality Type
hi def link ovenNamespace Type
hi def link ovenImportNs Type
hi def link ovenModel Type
hi def link ovenMember Constant
hi def link ovenThreatClass Constant
hi def link ovenRefineMetric Constant
hi def link ovenEstimatorName Constant
hi def link ovenThreatThreshold Number
hi def link ovenModifier StorageClass
hi def link ovenThreatMode StorageClass
hi def link ovenRefineModifier StorageClass
hi def link ovenThreat String
hi def link ovenThreatIn Keyword
hi def link ovenClaimRealizes Keyword
hi def link ovenRefineField Label
hi def link ovenRefineUnit Keyword
hi def link ovenRefineAssign Operator
hi def link ovenParam Identifier
hi def link ovenRefineParam Identifier
hi def link ovenClaimPr Function
hi def link ovenClaimAdv Function

let b:current_syntax = "oven"
