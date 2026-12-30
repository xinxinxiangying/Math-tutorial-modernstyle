// Render every protected math span with KaTeX so the HTML is static and offline-readable.
const fs = require('fs');
const katex = require(process.argv[2]);
const input = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const output = [];
let failed = 0;
for (let i = 0; i < input.length; i++) {
  const item = input[i];
  try {
    const html = katex.renderToString(item.tex, {
      displayMode: item.display,
      throwOnError: true,
      strict: 'ignore',
      trust: false,
      output: 'html',
      macros: { '\\R': '\\mathbb{R}', '\\Q': '\\mathbb{Q}', '\\N': '\\mathbb{N}', '\\Z': '\\mathbb{Z}' }
    });
    output[i] = html;
  } catch (e) {
    failed++;
    process.stderr.write('MATH ERROR #' + i + ': ' + item.tex.replace(/\n/g, ' ') + '\n  ' + e.message + '\n');
    output[i] = '<span class="math-error">' + String(item.tex).replace(/[&<>]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;'}[c])) + '</span>';
  }
}
fs.writeFileSync(process.argv[4], JSON.stringify(output));
if (failed) process.exit(2);
